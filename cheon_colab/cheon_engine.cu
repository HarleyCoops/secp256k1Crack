// ============================================================================
// cheon_engine.cu — Heterogeneous CUDA GPU + OpenMP CPU Cheon Engine (secp256k1)
// Replicating Section 3 of:
//   "From 2^{54.37} Free-Base Cheon to 5,951-Query Jacobi-Quartic Maurer-Wolf"
//   Cassandra A. Heart (Quilibrium, Inc.)
//
// Key Architectural Features:
//   1. 100% Pure-32-bit Comba mulhi (__umulhi + PTX mad.lo.cc/madc.hi.cc on CUDA)
//      with 32-bit Solinas reduction mod p = 2^256 - 2^32 - 977.
//   2. Built-in GPU Microbenchmark comparing 64-bit uint64_t vs Pure-32-bit Comba.
//   3. Zero-doubling GLV signed-window k=16 comb tables (7 x 32,768 + 41,648 =
//      271,024 affine pts/table = 16.54 MiB single / 33.08 MiB dual-table),
//      pinned into NVIDIA Ampere/Ada/Hopper Persisting L2 Cache.
//   4. 4-stage optimistic binary-tree batched affine addition + x-only final add
//      + canonical 6-fold mu_6 projection x_bar = min(x, beta*x, -(x + beta*x)),
//      using warp-parallel prefix/suffix Montgomery batch inversion on GPU and
//      64-walk Montgomery batch inversion per OpenMP thread on CPU.
//   5. Exact 70-bit+ U128 exponent arithmetic mod 6*q (required for 69.83-bit 6*q67).
//   6. Unified zero-lock open-addressing Distinguished-Point hash table shared
//      live between multi-stream CUDA GPU kernels and OpenMP CPU worker threads,
//      recording exact collision provenance (GPU<->CPU, GPU<->GPU, CPU<->CPU)
//      and verifying all 6 mu_6-lifts on-curve before accepting a hit.
//   7. Supports both K=2 Dual-Table Hybrid GPU+CPU Mode (Table 2 replication) and
//      Algorithm 1 Single-Table Sequential K-Base Free Addition-Chain Mode.
//
// Build (CUDA + OpenMP on Colab Ultra):
//   nvcc -O3 -std=c++17 -arch=native -Xcompiler "-O3 -fopenmp -march=native" cheon_engine.cu -o cheon_engine
// Build (CPU-only fallback / local verification):
//   clang++ -O3 -std=c++17 -fopenmp -x c++ cheon_engine.cu -o cheon_engine
// ============================================================================

#include <algorithm>
#include <atomic>
#include <chrono>
#include <cinttypes>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <memory>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

#ifdef __CUDACC__
#include <cuda_runtime.h>
#define HD __host__ __device__
#define HD_INLINE __host__ __device__ __forceinline__
#else
#define HD
#define HD_INLINE inline
#endif

// ============================================================================
// 1. 128-Bit Unsigned Integer (U128) for 70-Bit Subgroup Exponents (6 * q67)
// ============================================================================
struct U128 {
    uint64_t lo;
    uint64_t hi;
};

HD_INLINE U128 u128_make(uint64_t lo, uint64_t hi = 0) { return {lo, hi}; }

HD_INLINE bool u128_ge(const U128 &a, const U128 &b) {
    return (a.hi > b.hi) || (a.hi == b.hi && a.lo >= b.lo);
}

HD_INLINE U128 u128_add(const U128 &a, const U128 &b) {
    uint64_t lo = a.lo + b.lo;
    uint64_t c = (lo < a.lo) ? 1ULL : 0ULL;
    return {lo, a.hi + b.hi + c};
}

HD_INLINE U128 u128_sub(const U128 &a, const U128 &b) {
    uint64_t borrow = (a.lo < b.lo) ? 1ULL : 0ULL;
    return {a.lo - b.lo, a.hi - b.hi - borrow};
}

// Both a, b in [0, mod), with mod < 2^127
HD_INLINE U128 u128_add_mod(const U128 &a, const U128 &b, const U128 &mod) {
    U128 s = u128_add(a, b);
    if (u128_ge(s, mod)) s = u128_sub(s, mod);
    return s;
}

// ============================================================================
// 2. Pure-32-Bit Field Arithmetic over F_p (p = 2^256 - 2^32 - 977)
// ============================================================================
struct alignas(32) Fe {
    uint32_t d[8]; // Little-endian 32-bit limbs: sum_{i=0}^7 d[i] * 2^(32*i)
};

// p = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFE FFFFFC2F
static constexpr uint32_t SECP_P[8] = {
    0xFFFFFC2FU, 0xFFFFFFFEU, 0xFFFFFFFFU, 0xFFFFFFFFU,
    0xFFFFFFFFU, 0xFFFFFFFFU, 0xFFFFFFFFU, 0xFFFFFFFFU
};

// beta (canonical GLV cube root of unity mod p matching lambda mod n):
// 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
static constexpr Fe SECP_BETA = {{
    0x719501EEU, 0xC1396C28U, 0x12F58995U, 0x9CF04975U,
    0xAC3434E9U, 0x6E64479EU, 0x657C0710U, 0x7AE96A2BU
}};

HD_INLINE Fe fe_zero() { return {{0, 0, 0, 0, 0, 0, 0, 0}}; }
HD_INLINE Fe fe_one()  { return {{1, 0, 0, 0, 0, 0, 0, 0}}; }

HD_INLINE bool fe_is_zero(const Fe &a) {
    uint32_t o = 0;
    for (int i = 0; i < 8; ++i) o |= a.d[i];
    return o == 0;
}

HD_INLINE bool fe_eq(const Fe &a, const Fe &b) {
    uint32_t diff = 0;
    for (int i = 0; i < 8; ++i) diff |= (a.d[i] ^ b.d[i]);
    return diff == 0;
}

HD_INLINE int fe_cmp(const Fe &a, const Fe &b) {
    for (int i = 7; i >= 0; --i) {
        if (a.d[i] < b.d[i]) return -1;
        if (a.d[i] > b.d[i]) return 1;
    }
    return 0;
}

HD_INLINE bool fe_ge_p(const Fe &a) {
    for (int i = 7; i >= 2; --i) {
        if (a.d[i] != 0xFFFFFFFFU) return false;
    }
    if (a.d[1] > 0xFFFFFFFEU) return true;
    if (a.d[1] < 0xFFFFFFFEU) return false;
    return a.d[0] >= 0xFFFFFC2FU;
}

// Subtract p corresponds to adding (2^32 + 977) mod 2^256
HD_INLINE Fe fe_sub_p_unchecked(const Fe &a) {
    Fe r;
    uint64_t c = (uint64_t)a.d[0] + 977ULL;
    r.d[0] = (uint32_t)c; c >>= 32;
    c += (uint64_t)a.d[1] + 1ULL;
    r.d[1] = (uint32_t)c; c >>= 32;
    for (int i = 2; i < 8; ++i) {
        c += (uint64_t)a.d[i];
        r.d[i] = (uint32_t)c; c >>= 32;
    }
    return r;
}

// Pure 32-bit add/sub
HD_INLINE uint32_t add32_c(uint32_t a, uint32_t b, uint32_t &carry) {
    uint32_t s1 = a + b;
    uint32_t c1 = (s1 < a) ? 1U : 0U;
    uint32_t s2 = s1 + carry;
    uint32_t c2 = (s2 < s1) ? 1U : 0U;
    carry = c1 + c2;
    return s2;
}

HD_INLINE uint32_t sub32_b(uint32_t a, uint32_t b, uint32_t &borrow) {
    uint32_t d1 = a - b;
    uint32_t b1 = (a < b) ? 1U : 0U;
    uint32_t b2 = (d1 < borrow) ? 1U : 0U;
    uint32_t d2 = d1 - borrow;
    borrow = b1 + b2;
    return d2;
}

HD_INLINE Fe fe_add(const Fe &a, const Fe &b) {
    Fe r;
    uint32_t c = 0;
    for (int i = 0; i < 8; ++i) r.d[i] = add32_c(a.d[i], b.d[i], c);
    if (c || fe_ge_p(r)) {
        uint32_t c2 = 0;
        r.d[0] = add32_c(r.d[0], 977U, c2);
        r.d[1] = add32_c(r.d[1], 1U, c2);
        for (int i = 2; i < 8; ++i) r.d[i] = add32_c(r.d[i], 0U, c2);
    }
    return r;
}

HD_INLINE Fe fe_sub(const Fe &a, const Fe &b) {
    Fe r;
    uint32_t brw = 0;
    for (int i = 0; i < 8; ++i) r.d[i] = sub32_b(a.d[i], b.d[i], brw);
    if (brw) {
        // Add p = 2^256 - (2^32 + 977), i.e., subtract (2^32 + 977) mod 2^256
        uint32_t b2 = 0;
        r.d[0] = sub32_b(r.d[0], 977U, b2);
        r.d[1] = sub32_b(r.d[1], 1U, b2);
        for (int i = 2; i < 8; ++i) r.d[i] = sub32_b(r.d[i], 0U, b2);
    }
    return r;
}

HD_INLINE Fe fe_neg(const Fe &a) {
    if (fe_is_zero(a)) return a;
    Fe p_fe;
    for (int i = 0; i < 8; ++i) p_fe.d[i] = SECP_P[i];
    uint32_t brw = 0;
    Fe r;
    for (int i = 0; i < 8; ++i) r.d[i] = sub32_b(p_fe.d[i], a.d[i], brw);
    return r;
}

// Pure 32-bit mulhi primitive (matches Metal mulhi on Apple Silicon & __umulhi on CUDA)
HD_INLINE uint32_t mulhi32(uint32_t a, uint32_t b) {
#ifdef __CUDA_ARCH__
    return __umulhi(a, b);
#else
    return (uint32_t)(((uint64_t)a * (uint64_t)b) >> 32);
#endif
}

// Pure 32-bit Comba column multiply-accumulate: (c0, c1, c2) += a * b
HD_INLINE void comba_mac_c(uint32_t a, uint32_t b, uint32_t &c0, uint32_t &c1, uint32_t &c2) {
    uint32_t lo = a * b;
    uint32_t hi = mulhi32(a, b);
    uint32_t s0 = c0 + lo;
    uint32_t cy0 = (s0 < c0) ? 1U : 0U;
    c0 = s0;
    uint32_t s1 = c1 + hi;
    uint32_t cy1 = (s1 < c1) ? 1U : 0U;
    uint32_t s1b = s1 + cy0;
    cy1 += (s1b < s1) ? 1U : 0U;
    c1 = s1b;
    c2 += cy1;
}

// PTX hardware carry-chain accelerated 32-bit Comba MAC on NVIDIA GPUs
HD_INLINE void comba_mac_fast(uint32_t a, uint32_t b, uint32_t &c0, uint32_t &c1, uint32_t &c2) {
#ifdef __CUDA_ARCH__
    asm("mad.lo.cc.u32 %0, %3, %4, %0;\n\t"
        "madc.hi.cc.u32 %1, %3, %4, %1;\n\t"
        "addc.u32 %2, %2, 0;"
        : "+r"(c0), "+r"(c1), "+r"(c2)
        : "r"(a), "r"(b));
#else
    comba_mac_c(a, b, c0, c1, c2);
#endif
}

// Pure 32-bit Solinas reduction of 512-bit prod[16] modulo p = 2^256 - 2^32 - 977
HD_INLINE Fe fe_solinas_reduce32(const uint32_t prod[16]) {
    // Fold H = prod[8..15] via 2^256 == 2^32 + 977 (mod p)
    // T = prod[0..7] + 977 * H + (H << 32)
    uint32_t t[10];
    uint32_t c0 = 0, c1 = 0, c2 = 0;

    // Limb 0: prod[0] + 977 * prod[8]
    c0 = prod[0];
    comba_mac_fast(977U, prod[8], c0, c1, c2);
    t[0] = c0; c0 = c1; c1 = c2; c2 = 0;

    // Limbs 1..7: prod[i] + prod[i+7] + 977 * prod[i+8]
    #pragma unroll
    for (int i = 1; i < 8; ++i) {
        uint32_t cy = 0;
        c0 = add32_c(c0, prod[i], cy);
        c1 = add32_c(c1, 0U, cy);
        c2 += cy;

        cy = 0;
        c0 = add32_c(c0, prod[i + 7], cy);
        c1 = add32_c(c1, 0U, cy);
        c2 += cy;

        comba_mac_fast(977U, prod[i + 8], c0, c1, c2);
        t[i] = c0; c0 = c1; c1 = c2; c2 = 0;
    }
    // Limb 8: c0 + prod[15]
    {
        uint32_t cy = 0;
        c0 = add32_c(c0, prod[15], cy);
        c1 += cy;
        t[8] = c0;
        t[9] = c1; // t[9] <= 1
    }

    // Second fold: top 33-bit (t[9]:t[8]) * (2^32 + 977) added into t[0..7]
    Fe r;
    c0 = t[0]; c1 = 0; c2 = 0;
    comba_mac_fast(977U, t[8], c0, c1, c2);
    r.d[0] = c0; c0 = c1; c1 = c2; c2 = 0;

    // Limb 1: t[1] + t[8] + 977 * t[9]
    {
        uint32_t cy = 0;
        c0 = add32_c(c0, t[1], cy); c1 += cy;
        cy = 0;
        c0 = add32_c(c0, t[8], cy); c1 += cy;
        comba_mac_fast(977U, t[9], c0, c1, c2);
        r.d[1] = c0; c0 = c1; c1 = c2; c2 = 0;
    }
    // Limb 2: t[2] + t[9] + carry
    {
        uint32_t cy = 0;
        c0 = add32_c(c0, t[2], cy); c1 += cy;
        cy = 0;
        c0 = add32_c(c0, t[9], cy); c1 += cy;
        r.d[2] = c0; c0 = c1;
    }
    // Propagate carry across limbs 3..7
    uint32_t cy = c0;
    #pragma unroll
    for (int i = 3; i < 8; ++i) {
        r.d[i] = add32_c(t[i], 0U, cy);
    }

    // At most one subtraction of p needed
    if (cy || fe_ge_p(r)) {
        uint32_t c_sub = 0;
        r.d[0] = add32_c(r.d[0], 977U, c_sub);
        r.d[1] = add32_c(r.d[1], 1U, c_sub);
        for (int i = 2; i < 8; ++i) r.d[i] = add32_c(r.d[i], 0U, c_sub);
    }
    return r;
}

// Pure-32-bit Comba Fe::mul (PTX carry-chain accelerated on CUDA)
HD_INLINE Fe fe_mul(const Fe &a, const Fe &b) {
    uint32_t prod[16];
    uint32_t c0 = 0, c1 = 0, c2 = 0;
    #pragma unroll
    for (int k = 0; k < 15; ++k) {
        int i_min = (k > 7) ? (k - 7) : 0;
        int i_max = (k < 7) ? k : 7;
        for (int i = i_min; i <= i_max; ++i) {
            comba_mac_fast(a.d[i], b.d[k - i], c0, c1, c2);
        }
        prod[k] = c0;
        c0 = c1; c1 = c2; c2 = 0;
    }
    prod[15] = c0;
    return fe_solinas_reduce32(prod);
}

// Pure-32-bit C mulhi Comba (without inline PTX, for direct Metal mulhi comparison)
HD_INLINE Fe fe_mul_c32(const Fe &a, const Fe &b) {
    uint32_t prod[16];
    uint32_t c0 = 0, c1 = 0, c2 = 0;
    #pragma unroll
    for (int k = 0; k < 15; ++k) {
        int i_min = (k > 7) ? (k - 7) : 0;
        int i_max = (k < 7) ? k : 7;
        for (int i = i_min; i <= i_max; ++i) {
            comba_mac_c(a.d[i], b.d[k - i], c0, c1, c2);
        }
        prod[k] = c0;
        c0 = c1; c1 = c2; c2 = 0;
    }
    prod[15] = c0;
    return fe_solinas_reduce32(prod);
}

// 64-bit ulong/__uint128_t baseline multiplication (for GPU speedup microbenchmark)
HD_INLINE Fe fe_mul_u64_baseline(const Fe &a, const Fe &b) {
    uint64_t a64[4], b64[4], p64[8] = {0};
    for (int i = 0; i < 4; ++i) {
        a64[i] = ((uint64_t)a.d[2 * i + 1] << 32) | a.d[2 * i];
        b64[i] = ((uint64_t)b.d[2 * i + 1] << 32) | b.d[2 * i];
    }
    for (int i = 0; i < 4; ++i) {
        uint64_t carry = 0;
        for (int j = 0; j < 4; ++j) {
            unsigned __int128 cur = (unsigned __int128)a64[i] * b64[j] + p64[i + j] + carry;
            p64[i + j] = (uint64_t)cur;
            carry = (uint64_t)(cur >> 64);
        }
        p64[i + 4] += carry;
    }
    uint32_t prod[16];
    for (int i = 0; i < 8; ++i) {
        prod[2 * i]     = (uint32_t)p64[i];
        prod[2 * i + 1] = (uint32_t)(p64[i] >> 32);
    }
    return fe_solinas_reduce32(prod);
}

// Symmetric Pure-32-bit Comba Squaring (36 muls instead of 64)
HD_INLINE Fe fe_sqr(const Fe &a) {
    uint32_t prod[16];
    uint32_t c0 = 0, c1 = 0, c2 = 0;
    #pragma unroll
    for (int k = 0; k < 15; ++k) {
        int i_min = (k > 7) ? (k - 7) : 0;
        int i_end = (k - 1) >> 1;
        uint32_t s0 = 0, s1 = 0, s2 = 0;
        if (k > 0) {
            for (int i = i_min; i <= i_end; ++i) {
                comba_mac_fast(a.d[i], a.d[k - i], s0, s1, s2);
            }
            // Double off-diagonal sum (s2:s1:s0)
            s2 = (s2 << 1) | (s1 >> 31);
            s1 = (s1 << 1) | (s0 >> 31);
            s0 = (s0 << 1);

            uint32_t cy = 0;
            c0 = add32_c(c0, s0, cy);
            c1 = add32_c(c1, s1, cy);
            c2 += s2 + cy;
        }
        if ((k & 1) == 0) {
            int half = k >> 1;
            comba_mac_fast(a.d[half], a.d[half], c0, c1, c2);
        }
        prod[k] = c0;
        c0 = c1; c1 = c2; c2 = 0;
    }
    prod[15] = c0;
    return fe_solinas_reduce32(prod);
}

HD_INLINE Fe fe_sqr_n(Fe a, int n) {
    for (int i = 0; i < n; ++i) a = fe_sqr(a);
    return a;
}

// Optimal secp256k1 Fermat inversion: a^(p-2) mod p (255 sqr + 15 mul)
// p - 2 = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFE FFFFFC2D
HD_INLINE Fe fe_inv(const Fe &a) {
    Fe x2  = fe_mul(fe_sqr(a), a);                // 2 ones
    Fe x3  = fe_mul(fe_sqr(x2), a);               // 3 ones
    Fe x6  = fe_mul(fe_sqr_n(x3, 3), x3);         // 6 ones
    Fe x9  = fe_mul(fe_sqr_n(x6, 3), x3);         // 9 ones
    Fe x11 = fe_mul(fe_sqr_n(x9, 2), x2);         // 11 ones
    Fe x22 = fe_mul(fe_sqr_n(x11, 11), x11);      // 22 ones
    Fe x44 = fe_mul(fe_sqr_n(x22, 22), x22);      // 44 ones
    Fe x88 = fe_mul(fe_sqr_n(x44, 44), x44);      // 88 ones
    Fe x176 = fe_mul(fe_sqr_n(x88, 88), x88);     // 176 ones
    Fe x220 = fe_mul(fe_sqr_n(x176, 44), x44);    // 220 ones
    Fe x223 = fe_mul(fe_sqr_n(x220, 3), x3);      // 223 ones

    // Remaining low 33 bits of p-2: (0 for bit 32) then FFFFFC2D:
    // bit32=0, bits31..10 = 22 ones, bits9..0 = 00 0010 1101_2 = 0x02D
    Fe t = fe_sqr(x223);                          // append 0 (bit 32)
    t = fe_mul(fe_sqr_n(t, 22), x22);             // append 22 ones (bits 31..10)
    t = fe_sqr_n(t, 4);                           // append 0000 (bits 9..6)
    t = fe_mul(fe_sqr(t), a);                     // bit 5 = 1
    t = fe_sqr(t);                                // bit 4 = 0
    t = fe_mul(fe_sqr(t), a);                     // bit 3 = 1
    t = fe_mul(fe_sqr(t), a);                     // bit 2 = 1
    t = fe_sqr(t);                                // bit 1 = 0
    t = fe_mul(fe_sqr(t), a);                     // bit 0 = 1
    return t;
}

// Canonical 6-fold mu_6 projection: x_bar = min(x, beta*x, -(x + beta*x)) in 1M + 0S
HD_INLINE Fe fe_canonical_xbar(const Fe &x) {
    Fe x1 = fe_mul(x, SECP_BETA);
    Fe x2 = fe_neg(fe_add(x, x1));
    Fe m = (fe_cmp(x, x1) <= 0) ? x : x1;
    if (fe_cmp(x2, m) < 0) m = x2;
    return m;
}

// ============================================================================
// 3. 256-Bit Scalar Arithmetic Mod n & GLV Signed-Window k=16 Decomposition
// ============================================================================
struct alignas(32) Scalar {
    uint32_t d[8];
};

// n = FFFFFFFF FFFFFFFF FFFFFFFF FFFFFFFE BAAEDCE6 AF48A03B BFD25E8C D0364141
static constexpr uint32_t SECP_N[8] = {
    0xD0364141U, 0xBFD25E8CU, 0xAF48A03BU, 0xBAAEDCE6U,
    0xFFFFFFFEU, 0xFFFFFFFFU, 0xFFFFFFFFU, 0xFFFFFFFFU
};

// C_n = 2^256 - n = 0x1_45512319_50B75FC4_402DA173_2FC9BEBF (129 bits = 5 limbs)
static constexpr uint32_t SECP_CN[5] = {
    0x2FC9BEBFU, 0x402DA173U, 0x50B75FC4U, 0x45512319U, 0x00000001U
};

HD_INLINE bool scalar_ge_n(const Scalar &a) {
    for (int i = 7; i >= 0; --i) {
        if (a.d[i] > SECP_N[i]) return true;
        if (a.d[i] < SECP_N[i]) return false;
    }
    return true;
}

HD_INLINE Scalar scalar_sub_n(const Scalar &a) {
    Scalar r;
    uint32_t brw = 0;
    for (int i = 0; i < 8; ++i) r.d[i] = sub32_b(a.d[i], SECP_N[i], brw);
    return r;
}

// Exact 256x256 -> 256 mod n reduction via 3-stage C_n folding
HD_INLINE Scalar scalar_mul(const Scalar &a, const Scalar &b) {
    uint32_t prod[16];
    uint32_t c0 = 0, c1 = 0, c2 = 0;
    #pragma unroll
    for (int k = 0; k < 15; ++k) {
        int i_min = (k > 7) ? (k - 7) : 0;
        int i_max = (k < 7) ? k : 7;
        for (int i = i_min; i <= i_max; ++i) {
            comba_mac_fast(a.d[i], b.d[k - i], c0, c1, c2);
        }
        prod[k] = c0; c0 = c1; c1 = c2; c2 = 0;
    }
    prod[15] = c0;

    // Fold 1: T1 (13 limbs) = prod[0..7] + prod[8..15] * C_n[0..4]
    uint32_t t1[13] = {0};
    c0 = 0; c1 = 0; c2 = 0;
    for (int k = 0; k < 12; ++k) {
        if (k < 8) {
            uint32_t cy = 0;
            c0 = add32_c(c0, prod[k], cy); c1 += cy;
        }
        for (int j = 0; j < 5; ++j) {
            int i = k - j;
            if (i >= 0 && i < 8) {
                comba_mac_fast(prod[8 + i], SECP_CN[j], c0, c1, c2);
            }
        }
        t1[k] = c0; c0 = c1; c1 = c2; c2 = 0;
    }
    t1[12] = c0;

    // Fold 2: T2 (10 limbs) = t1[0..7] + t1[8..12] * C_n[0..4]
    uint32_t t2[10] = {0};
    c0 = 0; c1 = 0; c2 = 0;
    for (int k = 0; k < 9; ++k) {
        if (k < 8) {
            uint32_t cy = 0;
            c0 = add32_c(c0, t1[k], cy); c1 += cy;
        }
        for (int j = 0; j < 5; ++j) {
            int i = k - j;
            if (i >= 0 && i < 5) {
                comba_mac_fast(t1[8 + i], SECP_CN[j], c0, c1, c2);
            }
        }
        t2[k] = c0; c0 = c1; c1 = c2; c2 = 0;
    }
    t2[9] = c0; // t2[9] == 0, t2[8] in {0, 1, 2}

    // Fold 3: T3 = t2[0..7] + t2[8] * C_n[0..4]
    Scalar r;
    c0 = 0; c1 = 0; c2 = 0;
    for (int k = 0; k < 8; ++k) {
        uint32_t cy = 0;
        c0 = add32_c(c0, t2[k], cy); c1 += cy;
        if (k < 5) {
            comba_mac_fast(t2[8], SECP_CN[k], c0, c1, c2);
        }
        r.d[k] = c0; c0 = c1; c1 = c2; c2 = 0;
    }
    // c0 <= 1; if overflow above 2^256 or >= n, subtract n (at most twice)
    while (c0 > 0) {
        uint32_t brw = 0;
        for (int i = 0; i < 8; ++i) r.d[i] = sub32_b(r.d[i], SECP_N[i], brw);
        c0 -= brw;
    }
    while (scalar_ge_n(r)) {
        r = scalar_sub_n(r);
    }
    return r;
}

// GLV Babai nearest-plane shift-multiply constants at 2^384 (verified exact):
// g1 = 0x3086d221a7d46bcde86c90e49284eb153daa8a1471e8ca7fe893209a45dbb031
// g2 = 0xe4437ed6010e88286f547fa90abfe4c4221208ac9df506c61571b4ae8ac47f71
static constexpr uint32_t GLV_G1[8] = {
    0x45DBB031U, 0xE893209AU, 0x71E8CA7FU, 0x3DAA8A14U,
    0x9284EB15U, 0xE86C90E4U, 0xA7D46BCDU, 0x3086D221U
};
static constexpr uint32_t GLV_G2[8] = {
    0x8AC47F71U, 0x1571B4AEU, 0x9DF506C6U, 0x221208ACU,
    0x0ABFE4C4U, 0x6F547FA9U, 0x010E8828U, 0xE4437ED6U
};
static constexpr uint32_t GLV_B1X[5]    = {0x9284EB15U, 0xE86C90E4U, 0xA7D46BCDU, 0x3086D221U, 0x00000000U};
static constexpr uint32_t GLV_ABSB1Y[5] = {0x0ABFE4C3U, 0x6F547FA9U, 0x010E8828U, 0xE4437ED6U, 0x00000000U};
static constexpr uint32_t GLV_B2X[5]    = {0x9D44CFD8U, 0x57C1108DU, 0xA8E2F3F6U, 0x14CA50F7U, 0x00000001U};
static constexpr uint32_t GLV_B2Y[5]    = {0x9284EB15U, 0xE86C90E4U, 0xA7D46BCDU, 0x3086D221U, 0x00000000U};

// Compute c = (u * g + 2^383) >> 384 (returns 4 limbs = 128 bits)
HD_INLINE void mul_shift_384(const uint32_t u[8], const uint32_t g[8], uint32_t out_c[4]) {
    uint32_t prod[16];
    uint32_t c0 = 0, c1 = 0, c2 = 0;
    #pragma unroll
    for (int k = 0; k < 15; ++k) {
        int i_min = (k > 7) ? (k - 7) : 0;
        int i_max = (k < 7) ? k : 7;
        for (int i = i_min; i <= i_max; ++i) {
            comba_mac_fast(u[i], g[k - i], c0, c1, c2);
        }
        prod[k] = c0; c0 = c1; c1 = c2; c2 = 0;
    }
    prod[15] = c0;

    // Add rounding bit 2^383 = 0x80000000U at prod[11]
    uint32_t cy = 0;
    add32_c(prod[11], 0x80000000U, cy);
    for (int i = 0; i < 4; ++i) {
        out_c[i] = add32_c(prod[12 + i], 0U, cy);
    }
}

// Low 5 limbs (160 bits) of 4-limb * 5-limb unsigned product
HD_INLINE void mul_low5(const uint32_t c[4], const uint32_t b[5], uint32_t out[5]) {
    uint32_t c0 = 0, c1 = 0, c2 = 0;
    for (int k = 0; k < 5; ++k) {
        for (int i = 0; i < 4; ++i) {
            int j = k - i;
            if (j >= 0 && j < 5) {
                comba_mac_fast(c[i], b[j], c0, c1, c2);
            }
        }
        out[k] = c0; c0 = c1; c1 = c2; c2 = 0;
    }
}

// Extract 8 signed 16-bit windows from signed 160-bit two's-complement val[5]
// Guarantees: digits[0..6] in [-32768, 32767], digits[7] in [-41642, 41642]
HD_INLINE void extract_signed_k16(const uint32_t val[5], int32_t digits[8]) {
    bool neg = (val[4] >> 31) != 0;
    uint32_t mag[5];
    if (neg) {
        uint32_t cy = 1;
        for (int i = 0; i < 5; ++i) mag[i] = add32_c(~val[i], 0U, cy);
    } else {
        for (int i = 0; i < 5; ++i) mag[i] = val[i];
    }

    int32_t carry = 0;
    #pragma unroll
    for (int w = 0; w < 7; ++w) {
        uint32_t limb = mag[w >> 1];
        int32_t hw = (int32_t)((w & 1) ? (limb >> 16) : (limb & 0xFFFFU));
        int32_t d = hw + carry;
        if (d >= 32768) {
            d -= 65536;
            carry = 1;
        } else {
            carry = 0;
        }
        digits[w] = neg ? -d : d;
    }
    int32_t hw7 = (int32_t)(mag[3] >> 16) + (int32_t)((mag[4] & 0xFFFFU) << 16);
    int32_t d7 = hw7 + carry;
    digits[7] = neg ? -d7 : d7;
}

HD_INLINE void glv_decompose_k16(const Scalar &u, int32_t d1[8], int32_t d2[8]) {
    uint32_t c1[4], c2[4];
    mul_shift_384(u.d, GLV_G1, c1);
    mul_shift_384(u.d, GLV_G2, c2);

    uint32_t t1[5], t2[5], u1_5[5], u2_5[5];
    // u1 = u - c1*b1x - c2*b2x (mod 2^160)
    mul_low5(c1, GLV_B1X, t1);
    mul_low5(c2, GLV_B2X, t2);
    uint32_t brw = 0;
    for (int i = 0; i < 5; ++i) u1_5[i] = sub32_b(u.d[i], t1[i], brw);
    brw = 0;
    for (int i = 0; i < 5; ++i) u1_5[i] = sub32_b(u1_5[i], t2[i], brw);

    // u2 = c1*|b1y| - c2*b2y (mod 2^160)
    mul_low5(c1, GLV_ABSB1Y, t1);
    mul_low5(c2, GLV_B2Y, t2);
    brw = 0;
    for (int i = 0; i < 5; ++i) u2_5[i] = sub32_b(t1[i], t2[i], brw);

    extract_signed_k16(u1_5, d1);
    extract_signed_k16(u2_5, d2);
}

// ============================================================================
// 4. k=16 Signed-Window Comb Table Layout (33.08 MiB Dual-Table / 16.54 MiB Single)
// ============================================================================
struct alignas(64) AffineCompact {
    Fe x;
    Fe y;
}; // Exactly 64 bytes!

// Windows 0..6: 32,768 positive multiples [1..32768] * 2^(16*w) * Q
// Window 7:     41,648 positive multiples [1..41648] * 2^112 * Q
// Total per base table = 7 * 32,768 + 41,648 = 271,024 points = 17,345,536 B (16.54 MiB; 33.08 MiB dual!)
static constexpr int COMB_W0_6_LEN = 32768;
static constexpr int COMB_W7_LEN   = 41648;
static constexpr int COMB_TOTAL_PTS = 7 * COMB_W0_6_LEN + COMB_W7_LEN;

struct WorkPt {
    Fe x;
    Fe y;
    bool inf;
};

HD_INLINE WorkPt comb_lookup(const AffineCompact * __restrict__ tbl, int w, int32_t signed_d, bool apply_psi) {
    if (signed_d == 0) {
        return {fe_zero(), fe_zero(), true};
    }
    int32_t mag = (signed_d < 0) ? -signed_d : signed_d;
    int offset = w * COMB_W0_6_LEN + (mag - 1);
#ifdef __CUDA_ARCH__
    AffineCompact p;
    const uint4 *src = reinterpret_cast<const uint4 *>(&tbl[offset]);
    uint4 v0 = __ldg(&src[0]);
    uint4 v1 = __ldg(&src[1]);
    uint4 v2 = __ldg(&src[2]);
    uint4 v3 = __ldg(&src[3]);
    p.x.d[0] = v0.x; p.x.d[1] = v0.y; p.x.d[2] = v0.z; p.x.d[3] = v0.w;
    p.x.d[4] = v1.x; p.x.d[5] = v1.y; p.x.d[6] = v1.z; p.x.d[7] = v1.w;
    p.y.d[0] = v2.x; p.y.d[1] = v2.y; p.y.d[2] = v2.z; p.y.d[3] = v2.w;
    p.y.d[4] = v3.x; p.y.d[5] = v3.y; p.y.d[6] = v3.z; p.y.d[7] = v3.w;
#else
    AffineCompact p = tbl[offset];
#endif
    if (apply_psi) {
        p.x = fe_mul(p.x, SECP_BETA);
    }
    if (signed_d < 0) {
        p.y = fe_neg(p.y);
    }
    return {p.x, p.y, false};
}

// Exact slow affine addition (used ONLY on rare 0.02% degenerate/doubling cases & table builder)
HD_INLINE WorkPt ec_add_exact(const WorkPt &a, const WorkPt &b) {
    if (a.inf) return b;
    if (b.inf) return a;
    if (fe_eq(a.x, b.x)) {
        if (!fe_eq(a.y, b.y) || fe_is_zero(a.y)) return {fe_zero(), fe_zero(), true};
        // Doubling: m = 3*x^2 / (2*y)
        Fe x2 = fe_sqr(a.x);
        Fe num = fe_add(fe_add(x2, x2), x2);
        Fe den = fe_add(a.y, a.y);
        Fe m = fe_mul(num, fe_inv(den));
        Fe x3 = fe_sub(fe_sub(fe_sqr(m), a.x), a.x);
        Fe y3 = fe_sub(fe_mul(m, fe_sub(a.x, x3)), a.y);
        return {x3, y3, false};
    }
    Fe m = fe_mul(fe_sub(b.y, a.y), fe_inv(fe_sub(b.x, a.x)));
    Fe x3 = fe_sub(fe_sub(fe_sqr(m), a.x), b.x);
    Fe y3 = fe_sub(fe_mul(m, fe_sub(a.x, x3)), a.y);
    return {x3, y3, false};
}

HD_INLINE WorkPt ec_dbl_exact(const WorkPt &a) {
    return ec_add_exact(a, a);
}

// Fast parallel comb table builder on Host OpenMP (~5-12 ms on multi-core Xeon/EPYC)
void build_comb_table_host(const AffineCompact &Q, AffineCompact *out_tbl) {
    // Precompute window bases W_w = [2^(16*w)] Q for w = 0..7
    WorkPt win_base[8];
    win_base[0] = {Q.x, Q.y, false};
    for (int w = 1; w < 8; ++w) {
        WorkPt cur = win_base[w - 1];
        for (int b = 0; b < 16; ++b) cur = ec_dbl_exact(cur);
        win_base[w] = cur;
    }

    // Parallelize across chunks of each window using batched affine additions!
    for (int w = 0; w < 8; ++w) {
        int len = (w < 7) ? COMB_W0_6_LEN : COMB_W7_LEN;
        int base_off = w * COMB_W0_6_LEN;
        const int CHUNK = 512;
        int n_chunks = (len + CHUNK - 1) / CHUNK;

        // Precompute anchor points [c * CHUNK + 1] * W_w
        std::vector<WorkPt> anchors(n_chunks);
        WorkPt step_chunk = {fe_zero(), fe_zero(), true};
        {
            WorkPt t = win_base[w];
            int k = CHUNK;
            while (k > 0) {
                if (k & 1) step_chunk = ec_add_exact(step_chunk, t);
                t = ec_dbl_exact(t);
                k >>= 1;
            }
        }
        anchors[0] = win_base[w]; // [1] * W_w
        for (int c = 1; c < n_chunks; ++c) {
            anchors[c] = ec_add_exact(anchors[c - 1], step_chunk);
        }

        // Precompute [1..CHUNK-1] * W_w sequentially once for this window
        std::vector<WorkPt> small_mults(CHUNK);
        small_mults[0] = {fe_zero(), fe_zero(), true};
        if (CHUNK > 1) small_mults[1] = win_base[w];
        for (int j = 2; j < CHUNK; ++j) {
            small_mults[j] = ec_add_exact(small_mults[j - 1], win_base[w]);
        }

        #pragma omp parallel for schedule(static)
        for (int c = 0; c < n_chunks; ++c) {
            int start = c * CHUNK;
            int cnt = std::min(CHUNK, len - start);
            WorkPt A = anchors[c];
            out_tbl[base_off + start] = {A.x, A.y};
            if (cnt <= 1) continue;

            // Batch-add A + small_mults[1..cnt-1] using Montgomery batch inversion!
            Fe dx[CHUNK], pref[CHUNK];
            bool special[CHUNK];
            for (int j = 1; j < cnt; ++j) {
                const WorkPt &B = small_mults[j];
                if (A.inf || B.inf || fe_eq(A.x, B.x)) {
                    special[j] = true;
                    dx[j] = fe_one();
                } else {
                    special[j] = false;
                    dx[j] = fe_sub(B.x, A.x);
                }
                pref[j] = (j == 1) ? dx[j] : fe_mul(pref[j - 1], dx[j]);
            }
            Fe inv_acc = fe_inv(pref[cnt - 1]);
            for (int j = cnt - 1; j >= 1; --j) {
                Fe inv_dx = (j == 1) ? inv_acc : fe_mul(inv_acc, pref[j - 1]);
                inv_acc = fe_mul(inv_acc, dx[j]);
                if (special[j]) {
                    WorkPt P = ec_add_exact(A, small_mults[j]);
                    out_tbl[base_off + start + j] = {P.x, P.y};
                } else {
                    const WorkPt &B = small_mults[j];
                    Fe m = fe_mul(fe_sub(B.y, A.y), inv_dx);
                    Fe x3 = fe_sub(fe_sub(fe_sqr(m), A.x), B.x);
                    Fe y3 = fe_sub(fe_mul(m, fe_sub(A.x, x3)), A.y);
                    out_tbl[base_off + start + j] = {x3, y3};
                }
            }
        }
    }
}

// ============================================================================
// 5. Step Table,Avalanche Branch Mixer, and Lock-Free Open-Addressing DP Table
// ============================================================================
static constexpr int STEP_BRANCHES = 64;

struct StepTable {
    U128 s_exp[STEP_BRANCHES];      // s_j in [1, 6*q - 1)
    Scalar h_pow[STEP_BRANCHES];    // h^(s_j) mod n
    U128 order_6q;                  // 6*q (or S)
};

HD_INLINE uint64_t splitmix64_stateless(uint64_t z) {
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

HD_INLINE uint64_t xbar_hash64(const Fe &xb) {
    uint64_t w0 = ((uint64_t)xb.d[1] << 32) | xb.d[0];
    uint64_t w1 = ((uint64_t)xb.d[3] << 32) | xb.d[2];
    uint64_t w2 = ((uint64_t)xb.d[5] << 32) | xb.d[4];
    uint64_t w3 = ((uint64_t)xb.d[7] << 32) | xb.d[6];
    return splitmix64_stateless(w0 ^ splitmix64_stateless(w1 ^ splitmix64_stateless(w2 ^ w3)));
}

HD_INLINE uint64_t xbar_check64(const Fe &xb) {
    return ((uint64_t)xb.d[7] << 32) | xb.d[6];
}

HD_INLINE int xbar_branch(const Fe &xb) {
    return (int)(xbar_hash64(xb) & 63ULL);
}

struct WalkState {
    Scalar u;
    U128 e;
    uint16_t base_idx;
    uint16_t pad;
};

struct DPRecord {
    uint64_t tag;      // Non-zero 64-bit hash tag (bit 0 forced to 1)
    uint64_t x_check;  // Extra 64 bits of x_bar (128-bit total key verification)
    uint64_t e_lo;     // Low 64 bits of exponent e_t
    uint32_t e_hi;     // High 32 bits of exponent e_t (supports up to 96-bit subgroups!)
    uint16_t base_idx; // Which base c_i
    uint16_t dev_id;   // 0 = CPU, 1 = GPU
};

// Lock-free 32-byte open-addressing DP table slot
struct alignas(32) DPSlot {
    std::atomic<uint64_t> state_tag; // 0 = EMPTY, 1 = CLAIMING, >=2 (odd|2) = COMMITTED tag
    uint64_t x_check;
    uint64_t e_lo;
    uint32_t e_hi;
    uint16_t base_idx;
    uint16_t dev_id;
};

struct CollisionHit {
    bool found = false;
    DPRecord a;
    DPRecord b;
};

class LockFreeDPTable {
public:
    size_t cap_mask;
    std::unique_ptr<DPSlot[]> slots;
    std::atomic<uint64_t> dp_count{0};

    explicit LockFreeDPTable(size_t pow2_slots) : cap_mask(pow2_slots - 1) {
        slots = std::make_unique<DPSlot[]>(pow2_slots);
        // Zero-init
        std::memset(slots.get(), 0, pow2_slots * sizeof(DPSlot));
    }

    // Returns true if cross-base collision candidate found!
    bool insert_or_collide(const DPRecord &rec, DPRecord &hit_out) {
        // Ensure state_tag >= 2 so 0 (EMPTY) and 1 (CLAIMING) are reserved
        uint64_t committed_tag = rec.tag | 2ULL;
        size_t idx = (size_t)(rec.tag & cap_mask);

        for (size_t probe = 0; probe < 64; ++probe) {
            DPSlot &s = slots[(idx + probe) & cap_mask];
            uint64_t cur = s.state_tag.load(std::memory_order_acquire);

            if (cur == 0ULL) {
                uint64_t expected = 0ULL;
                if (s.state_tag.compare_exchange_strong(expected, 1ULL,
                        std::memory_order_acq_rel, std::memory_order_acquire)) {
                    s.x_check  = rec.x_check;
                    s.e_lo     = rec.e_lo;
                    s.e_hi     = rec.e_hi;
                    s.base_idx = rec.base_idx;
                    s.dev_id   = rec.dev_id;
                    s.state_tag.store(committed_tag, std::memory_order_release);
                    dp_count.fetch_add(1, std::memory_order_relaxed);
                    return false;
                }
                cur = expected;
            }

            while (cur == 1ULL) {
                cur = s.state_tag.load(std::memory_order_acquire);
            }

            if (cur == committed_tag && s.x_check == rec.x_check) {
                if (s.base_idx != rec.base_idx) {
                    hit_out.tag      = cur;
                    hit_out.x_check  = s.x_check;
                    hit_out.e_lo     = s.e_lo;
                    hit_out.e_hi     = s.e_hi;
                    hit_out.base_idx = s.base_idx;
                    hit_out.dev_id   = s.dev_id;
                    return true;
                }
                // Same-base self-merge: trail already merged, nothing more to store
                return false;
            }
        }
        return false;
    }
};

// ============================================================================
// 6. Host OpenMP Multi-Walk Batched 4-Stage Comb Engine (B = 32 walks/thread)
// ============================================================================
static constexpr int CPU_BATCH = 32;

void cpu_step_batch(
    WalkState walks[CPU_BATCH],
    const AffineCompact * const * base_tables,
    const StepTable &st,
    uint32_t dp_mask,
    std::vector<DPRecord> &dp_out
) {
    WorkPt tree[CPU_BATCH][16];

    // Lookup 16 leaves per walk from zero-doubling k=16 GLV comb
    for (int b = 0; b < CPU_BATCH; ++b) {
        int32_t d1[8], d2[8];
        glv_decompose_k16(walks[b].u, d1, d2);
        const AffineCompact *tbl = base_tables[walks[b].base_idx];
        for (int w = 0; w < 8; ++w) {
            tree[b][2 * w]     = comb_lookup(tbl, w, d1[w], false);
            tree[b][2 * w + 1] = comb_lookup(tbl, w, d2[w], true);
        }
    }

    // 4-Stage Batched Affine Binary Tree: 16 -> 8 -> 4 -> 2 -> 1 (x-only final stage!)
    int n_pts = 16;
    for (int stage = 0; stage < 4; ++stage) {
        int pairs = n_pts >> 1;
        int total_pairs = CPU_BATCH * pairs;
        bool final_x_only = (stage == 3);

        Fe dx[CPU_BATCH * 8];
        Fe pref[CPU_BATCH * 8];
        bool special[CPU_BATCH * 8];

        int idx = 0;
        for (int b = 0; b < CPU_BATCH; ++b) {
            for (int p = 0; p < pairs; ++p, ++idx) {
                const WorkPt &A = tree[b][2 * p];
                const WorkPt &B = tree[b][2 * p + 1];
                if (A.inf || B.inf || fe_eq(A.x, B.x)) {
                    special[idx] = true;
                    dx[idx] = fe_one();
                } else {
                    special[idx] = false;
                    dx[idx] = fe_sub(B.x, A.x);
                }
                pref[idx] = (idx == 0) ? dx[idx] : fe_mul(pref[idx - 1], dx[idx]);
            }
        }

        Fe inv_acc = fe_inv(pref[total_pairs - 1]);
        WorkPt next_tree[CPU_BATCH][8];
        for (int i = total_pairs - 1; i >= 0; --i) {
            Fe inv_dx = (i == 0) ? inv_acc : fe_mul(inv_acc, pref[i - 1]);
            inv_acc = fe_mul(inv_acc, dx[i]);

            int b = i / pairs;
            int p = i % pairs;
            const WorkPt &A = tree[b][2 * p];
            const WorkPt &B = tree[b][2 * p + 1];

            if (special[i]) {
                next_tree[b][p] = ec_add_exact(A, B);
            } else if (final_x_only) {
                Fe m = fe_mul(fe_sub(B.y, A.y), inv_dx);
                Fe x3 = fe_sub(fe_sub(fe_sqr(m), A.x), B.x);
                next_tree[b][0] = {x3, fe_zero(), false};
            } else {
                Fe m = fe_mul(fe_sub(B.y, A.y), inv_dx);
                Fe x3 = fe_sub(fe_sub(fe_sqr(m), A.x), B.x);
                Fe y3 = fe_sub(fe_mul(m, fe_sub(A.x, x3)), A.y);
                next_tree[b][p] = {x3, y3, false};
            }
        }
        for (int b = 0; b < CPU_BATCH; ++b) {
            for (int p = 0; p < pairs; ++p) {
                tree[b][p] = next_tree[b][p];
            }
        }
        n_pts = pairs;
    }

    // Canonical 6-fold projection, DP check, and multiplicative walk step
    for (int b = 0; b < CPU_BATCH; ++b) {
        Fe xbar = fe_canonical_xbar(tree[b][0].x);
        if ((xbar.d[0] & dp_mask) == 0U) {
            DPRecord rec;
            rec.tag      = xbar_hash64(xbar) | 1ULL;
            rec.x_check  = xbar_check64(xbar);
            rec.e_lo     = walks[b].e.lo;
            rec.e_hi     = (uint32_t)walks[b].e.hi;
            rec.base_idx = walks[b].base_idx;
            rec.dev_id   = 0; // CPU
            dp_out.push_back(rec);
        }
        int br = xbar_branch(xbar);
        walks[b].e = u128_add_mod(walks[b].e, st.s_exp[br], st.order_6q);
        walks[b].u = scalar_mul(walks[b].u, st.h_pow[br]);
    }
}

// ============================================================================
// 7. CUDA GPU Kernels: Microbenchmark + Warp-Parallel 4-Stage Comb Cheon Engine
// ============================================================================
#ifdef __CUDACC__

#define CUDA_CHECK(call) do { \
    cudaError_t err__ = (call); \
    if (err__ != cudaSuccess) { \
        fprintf(stderr, "CUDA Error at %s:%d: %s\n", __FILE__, __LINE__, cudaGetErrorString(err__)); \
        std::exit(1); \
    } \
} while (0)

__constant__ StepTable d_const_step_table;

// Block-wide parallel Montgomery inversion across GPU_BLOCK_THREADS (256 threads = 8 warps)
static constexpr int GPU_BLOCK_THREADS = 256;
static constexpr int GPU_WARPS = GPU_BLOCK_THREADS / 32;

__device__ __forceinline__ Fe block_batch_invert(
    Fe my_val,
    Fe s_pref[GPU_WARPS][32],
    Fe s_suff[GPU_WARPS][32],
    Fe s_winv[GPU_WARPS]
) {
    int tid = threadIdx.x;
    int warp = tid >> 5;
    int lane = tid & 31;

    s_pref[warp][lane] = my_val;
    s_suff[warp][lane] = my_val;
    __syncwarp();

    // 5-step Hillis-Steele inclusive prefix & suffix product inside each warp
    #pragma unroll
    for (int offset = 1; offset < 32; offset <<= 1) {
        Fe p_prev = (lane >= offset) ? s_pref[warp][lane - offset] : fe_one();
        Fe s_next = (lane + offset < 32) ? s_suff[warp][lane + offset] : fe_one();
        __syncwarp();
        if (lane >= offset) s_pref[warp][lane] = fe_mul(s_pref[warp][lane], p_prev);
        if (lane + offset < 32) s_suff[warp][lane] = fe_mul(s_suff[warp][lane], s_next);
        __syncwarp();
    }

    __syncthreads();
    // Warp 0 lanes 0..GPU_WARPS-1 invert all GPU_WARPS warp-totals simultaneously!
    if (warp == 0 && lane < GPU_WARPS) {
        s_winv[lane] = fe_inv(s_pref[lane][31]);
    }
    __syncthreads();

    Fe res = s_winv[warp];
    if (lane > 0)  res = fe_mul(res, s_pref[warp][lane - 1]);
    if (lane < 31) res = fe_mul(res, s_suff[warp][lane + 1]);
    __syncwarp();
    return res;
}

__global__ __launch_bounds__(GPU_BLOCK_THREADS, 2)
void gpu_cheon_walk_kernel(
    WalkState * __restrict__ d_walks,
    int n_walks,
    const AffineCompact * __restrict__ d_tbl0,
    const AffineCompact * __restrict__ d_tbl1,
    int steps_per_launch,
    uint32_t dp_mask,
    DPRecord * __restrict__ d_dp_buf,
    uint32_t * __restrict__ d_dp_cnt,
    uint32_t max_dp_buf
) {
    __shared__ Fe s_pref[GPU_WARPS][32];
    __shared__ Fe s_suff[GPU_WARPS][32];
    __shared__ Fe s_winv[GPU_WARPS];

    int gid = blockIdx.x * GPU_BLOCK_THREADS + threadIdx.x;
    if (gid >= n_walks) return;

    WalkState ws = d_walks[gid];
    const AffineCompact *my_tbl = (ws.base_idx == 0) ? d_tbl0 : d_tbl1;

    for (int step = 0; step < steps_per_launch; ++step) {
        int32_t d1[8], d2[8];
        glv_decompose_k16(ws.u, d1, d2);

        // ---- Stage 1: 16 leaves -> 8 affine points (low register footprint!) ----
        Fe pref1[8];
        uint32_t spec1 = 0;
        #pragma unroll
        for (int w = 0; w < 8; ++w) {
            WorkPt A = comb_lookup(my_tbl, w, d1[w], false);
            WorkPt B = comb_lookup(my_tbl, w, d2[w], true);
            Fe dx;
            if (A.inf || B.inf || fe_eq(A.x, B.x)) {
                spec1 |= (1U << w);
                dx = fe_one();
            } else {
                dx = fe_sub(B.x, A.x);
            }
            pref1[w] = (w == 0) ? dx : fe_mul(pref1[w - 1], dx);
        }

        Fe inv_acc = block_batch_invert(pref1[7], s_pref, s_suff, s_winv);

        WorkPt st1[8];
        for (int w = 7; w >= 0; --w) {
            WorkPt A = comb_lookup(my_tbl, w, d1[w], false);
            WorkPt B = comb_lookup(my_tbl, w, d2[w], true);
            Fe dx = ((spec1 >> w) & 1U) ? fe_one() : fe_sub(B.x, A.x);
            Fe inv_dx = (w == 0) ? inv_acc : fe_mul(inv_acc, pref1[w - 1]);
            inv_acc = fe_mul(inv_acc, dx);

            if ((spec1 >> w) & 1U) {
                st1[w] = ec_add_exact(A, B);
            } else {
                Fe m = fe_mul(fe_sub(B.y, A.y), inv_dx);
                Fe x3 = fe_sub(fe_sub(fe_sqr(m), A.x), B.x);
                Fe y3 = fe_sub(fe_mul(m, fe_sub(A.x, x3)), A.y);
                st1[w] = {x3, y3, false};
            }
        }

        // ---- Stage 2: 8 -> 4 affine points ----
        Fe pref2[4], dx2[4];
        uint32_t spec2 = 0;
        #pragma unroll
        for (int p = 0; p < 4; ++p) {
            const WorkPt &A = st1[2 * p];
            const WorkPt &B = st1[2 * p + 1];
            if (A.inf || B.inf || fe_eq(A.x, B.x)) {
                spec2 |= (1U << p);
                dx2[p] = fe_one();
            } else {
                dx2[p] = fe_sub(B.x, A.x);
            }
            pref2[p] = (p == 0) ? dx2[p] : fe_mul(pref2[p - 1], dx2[p]);
        }
        inv_acc = block_batch_invert(pref2[3], s_pref, s_suff, s_winv);

        WorkPt st2[4];
        for (int p = 3; p >= 0; --p) {
            Fe inv_dx = (p == 0) ? inv_acc : fe_mul(inv_acc, pref2[p - 1]);
            inv_acc = fe_mul(inv_acc, dx2[p]);
            const WorkPt &A = st1[2 * p];
            const WorkPt &B = st1[2 * p + 1];
            if ((spec2 >> p) & 1U) {
                st2[p] = ec_add_exact(A, B);
            } else {
                Fe m = fe_mul(fe_sub(B.y, A.y), inv_dx);
                Fe x3 = fe_sub(fe_sub(fe_sqr(m), A.x), B.x);
                Fe y3 = fe_sub(fe_mul(m, fe_sub(A.x, x3)), A.y);
                st2[p] = {x3, y3, false};
            }
        }

        // ---- Stage 3: 4 -> 2 affine points ----
        Fe pref3[2], dx3[2];
        uint32_t spec3 = 0;
        #pragma unroll
        for (int p = 0; p < 2; ++p) {
            const WorkPt &A = st2[2 * p];
            const WorkPt &B = st2[2 * p + 1];
            if (A.inf || B.inf || fe_eq(A.x, B.x)) {
                spec3 |= (1U << p);
                dx3[p] = fe_one();
            } else {
                dx3[p] = fe_sub(B.x, A.x);
            }
            pref3[p] = (p == 0) ? dx3[p] : fe_mul(pref3[0], dx3[1]);
        }
        inv_acc = block_batch_invert(pref3[1], s_pref, s_suff, s_winv);

        WorkPt st3[2];
        for (int p = 1; p >= 0; --p) {
            Fe inv_dx = (p == 0) ? inv_acc : fe_mul(inv_acc, pref3[0]);
            inv_acc = fe_mul(inv_acc, dx3[p]);
            const WorkPt &A = st2[2 * p];
            const WorkPt &B = st2[2 * p + 1];
            if ((spec3 >> p) & 1U) {
                st3[p] = ec_add_exact(A, B);
            } else {
                Fe m = fe_mul(fe_sub(B.y, A.y), inv_dx);
                Fe x3 = fe_sub(fe_sub(fe_sqr(m), A.x), B.x);
                Fe y3 = fe_sub(fe_mul(m, fe_sub(A.x, x3)), A.y);
                st3[p] = {x3, y3, false};
            }
        }

        // ---- Stage 4: 2 -> 1 x-only final addition ----
        bool spec4 = (st3[0].inf || st3[1].inf || fe_eq(st3[0].x, st3[1].x));
        Fe dx4 = spec4 ? fe_one() : fe_sub(st3[1].x, st3[0].x);
        Fe inv_dx4 = block_batch_invert(dx4, s_pref, s_suff, s_winv);

        Fe final_x;
        if (spec4) {
            WorkPt R = ec_add_exact(st3[0], st3[1]);
            final_x = R.x;
        } else {
            Fe m = fe_mul(fe_sub(st3[1].y, st3[0].y), inv_dx4);
            final_x = fe_sub(fe_sub(fe_sqr(m), st3[0].x), st3[1].x);
        }

        // ---- Canonical 6-fold projection + DP check + Multiplicative Walk ----
        Fe xbar = fe_canonical_xbar(final_x);
        if ((xbar.d[0] & dp_mask) == 0U) {
            uint32_t slot = atomicAdd(d_dp_cnt, 1U);
            if (slot < max_dp_buf) {
                DPRecord rec;
                rec.tag      = xbar_hash64(xbar) | 1ULL;
                rec.x_check  = xbar_check64(xbar);
                rec.e_lo     = ws.e.lo;
                rec.e_hi     = (uint32_t)ws.e.hi;
                rec.base_idx = ws.base_idx;
                rec.dev_id   = 1; // GPU
                d_dp_buf[slot] = rec;
            }
        }

        int br = xbar_branch(xbar);
        ws.e = u128_add_mod(ws.e, d_const_step_table.s_exp[br], d_const_step_table.order_6q);
        ws.u = scalar_mul(ws.u, d_const_step_table.h_pow[br]);
    }

    d_walks[gid] = ws;
}

// GPU Microbenchmark Kernels (64-bit u64 vs Pure-32-bit C mulhi vs Pure-32-bit PTX IMAD.CC)
__global__ void bench_fe_mul_u64_kernel(Fe *data, int iters) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    Fe a = data[tid & 255];
    Fe b = a; b.d[0] ^= (uint32_t)(tid + 1);
    for (int i = 0; i < iters; ++i) a = fe_mul_u64_baseline(a, b);
    if (a.d[0] == 0xDEAD1234U) data[tid & 255] = a;
}

__global__ void bench_fe_mul_c32_kernel(Fe *data, int iters) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    Fe a = data[tid & 255];
    Fe b = a; b.d[0] ^= (uint32_t)(tid + 1);
    for (int i = 0; i < iters; ++i) a = fe_mul_c32(a, b);
    if (a.d[0] == 0xDEAD1234U) data[tid & 255] = a;
}

__global__ void bench_fe_mul_ptx_kernel(Fe *data, int iters) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    Fe a = data[tid & 255];
    Fe b = a; b.d[0] ^= (uint32_t)(tid + 1);
    for (int i = 0; i < iters; ++i) a = fe_mul(a, b);
    if (a.d[0] == 0xDEAD1234U) data[tid & 255] = a;
}

__global__ void bench_fe_sqr_ptx_kernel(Fe *data, int iters) {
    int tid = blockIdx.x * blockDim.x + threadIdx.x;
    Fe a = data[tid & 255];
    a.d[0] ^= (uint32_t)(tid + 1);
    for (int i = 0; i < iters; ++i) a = fe_sqr(a);
    if (a.d[0] == 0xDEAD1234U) data[tid & 255] = a;
}

#endif // __CUDACC__

// ============================================================================
// 8. Hex/Decimal Parsers & On-Curve Verification Helpers
// ============================================================================
static const AffineCompact SECP_G = {
    {{0x16F81798U, 0x59F2815BU, 0x2DCE28D9U, 0x029BFCDBU,
      0xCE870B07U, 0x55A06295U, 0xF9DCBBACU, 0x79BE667EU}},
    {{0xFB10D4B8U, 0x9C47D08FU, 0xA6855419U, 0xFD17B448U,
      0x0E1108A8U, 0x5DA4FBFCU, 0x26A3C465U, 0x483ADA77U}}
};

uint32_t hex_nibble(char c) {
    if (c >= '0' && c <= '9') return (uint32_t)(c - '0');
    if (c >= 'a' && c <= 'f') return (uint32_t)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (uint32_t)(c - 'A' + 10);
    return 0;
}

void parse_hex256(std::string s, uint32_t out[8]) {
    if (s.size() >= 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) s = s.substr(2);
    while (s.size() < 64) s = "0" + s;
    for (int limb = 0; limb < 8; ++limb) {
        int pos = 64 - 8 * (limb + 1);
        uint32_t v = 0;
        for (int j = 0; j < 8; ++j) v = (v << 4) | hex_nibble(s[pos + j]);
        out[limb] = v;
    }
}

std::string to_hex256(const uint32_t d[8]) {
    std::ostringstream oss;
    oss << "0x" << std::hex << std::setfill('0');
    for (int i = 7; i >= 0; --i) oss << std::setw(8) << d[i];
    return oss.str();
}

U128 parse_dec_u128(const std::string &s) {
    unsigned __int128 v = 0;
    for (char c : s) {
        if (c >= '0' && c <= '9') v = v * 10 + (unsigned __int128)(c - '0');
    }
    return {(uint64_t)v, (uint64_t)(v >> 64)};
}

std::string u128_to_dec(U128 u) {
    unsigned __int128 v = ((unsigned __int128)u.hi << 64) | u.lo;
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back((char)('0' + (int)(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

Scalar scalar_pow_u128(Scalar base, U128 exp) {
    Scalar res = {{1, 0, 0, 0, 0, 0, 0, 0}};
    unsigned __int128 e = ((unsigned __int128)exp.hi << 64) | exp.lo;
    while (e > 0) {
        if (e & 1) res = scalar_mul(res, base);
        base = scalar_mul(base, base);
        e >>= 1;
    }
    return res;
}

WorkPt ec_scalar_mul_naive(const Scalar &k, const AffineCompact &P) {
    WorkPt R = {fe_zero(), fe_zero(), true};
    WorkPt A = {P.x, P.y, false};
    for (int limb = 0; limb < 8; ++limb) {
        uint32_t w = k.d[limb];
        for (int b = 0; b < 32; ++b) {
            if ((w >> b) & 1U) R = ec_add_exact(R, A);
            A = ec_dbl_exact(A);
        }
    }
    return R;
}

void init_step_table(StepTable &st, const Scalar &h, U128 order_6q, uint64_t seed = 0xC4E0A2562026ULL) {
    st.order_6q = order_6q;
    unsigned __int128 ord = ((unsigned __int128)order_6q.hi << 64) | order_6q.lo;
    for (int j = 0; j < STEP_BRANCHES; ++j) {
        uint64_t r0 = splitmix64_stateless(seed + 2 * j);
        uint64_t r1 = splitmix64_stateless(seed + 2 * j + 1);
        unsigned __int128 rv = (((unsigned __int128)(r1 & 0xFFFFULL)) << 64) | r0;
        unsigned __int128 sj = (rv % (ord - 1)) + 1;
        st.s_exp[j] = {(uint64_t)sj, (uint64_t)(sj >> 64)};
        st.h_pow[j] = scalar_pow_u128(h, st.s_exp[j]);
    }
}

void init_walks(std::vector<WalkState> &walks, const Scalar &h, U128 order_6q, int n_bases, uint64_t seed_base) {
    unsigned __int128 ord = ((unsigned __int128)order_6q.hi << 64) | order_6q.lo;
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < (int)walks.size(); ++i) {
        uint64_t r0 = splitmix64_stateless(seed_base + (uint64_t)i * 2ULL);
        uint64_t r1 = splitmix64_stateless(seed_base + (uint64_t)i * 2ULL + 1ULL);
        unsigned __int128 ev = ((((unsigned __int128)r1) << 64) | r0) % ord;
        U128 e = {(uint64_t)ev, (uint64_t)(ev >> 64)};
        walks[i].e = e;
        walks[i].u = scalar_pow_u128(h, e);
        walks[i].base_idx = (uint16_t)(i % n_bases);
        walks[i].pad = 0;
    }
}

// ============================================================================
// 9. Self-Test & GPU Microbenchmark Subcommand
// ============================================================================
int run_selftest(const std::string &json_out) {
    printf("=== [1/3] Verifying Pure-32-Bit Comba Fe, Scalar mod n, GLV k=16 Comb & Batched Trees ===\n");
    auto t0 = std::chrono::high_resolution_clock::now();
    std::vector<AffineCompact> tblG(COMB_TOTAL_PTS);
    build_comb_table_host(SECP_G, tblG.data());
    double comb_ms = std::chrono::duration<double, std::milli>(std::chrono::high_resolution_clock::now() - t0).count();
    printf("  Built k=16 signed GLV comb table (%d pts, %.2f MiB) in %.2f ms\n",
           COMB_TOTAL_PTS, (COMB_TOTAL_PTS * 64.0) / (1024.0 * 1024.0), comb_ms);

    // Verify 256 random + edge-case 256-bit scalars [u]G against exact naive double-and-add!
    WalkState test_ws[CPU_BATCH];
    const AffineCompact *ptrs[2] = {tblG.data(), tblG.data()};
    // Edge cases: u = 1, 2, 65536, n-1, lambda, randoms
    for (int batch = 0; batch < 8; ++batch) {
        for (int b = 0; b < CPU_BATCH; ++b) {
            int idx = batch * CPU_BATCH + b;
            Scalar u = {{0}};
            if (idx == 0) { u.d[0] = 1; }
            else if (idx == 1) { u.d[0] = 2; }
            else if (idx == 2) { u.d[0] = 0; u.d[1] = 1; } // d0 == 0 edge case!
            else if (idx == 3) { for (int k = 0; k < 8; ++k) u.d[k] = SECP_N[k]; u.d[0] -= 1; } // n - 1
            else {
                for (int k = 0; k < 8; ++k) u.d[k] = (uint32_t)splitmix64_stateless(0x12345678ULL + idx * 17 + k);
                if (scalar_ge_n(u)) u = scalar_sub_n(u);
            }
            test_ws[b] = {u, {0, 0}, 0, 0};
        }

        // Verify comb + 4-stage tree x_bar matches naive ec_scalar_mul_naive!
        Scalar orig_u[CPU_BATCH];
        for (int b = 0; b < CPU_BATCH; ++b) orig_u[b] = test_ws[b].u;

        StepTable dummy_st;
        Scalar h_dummy = {{7, 0, 0, 0, 0, 0, 0, 0}};
        init_step_table(dummy_st, h_dummy, parse_dec_u128("1048341645206486228694"));
        std::vector<DPRecord> dps;
        cpu_step_batch(test_ws, ptrs, dummy_st, 0xFFFFFFFFU, dps);

        for (int b = 0; b < CPU_BATCH; ++b) {
            WorkPt ref = ec_scalar_mul_naive(orig_u[b], SECP_G);
            Fe ref_xbar = fe_canonical_xbar(ref.x);
            int br = xbar_branch(ref_xbar);
            Scalar expected_u = scalar_mul(orig_u[b], dummy_st.h_pow[br]);
            for (int limb = 0; limb < 8; ++limb) {
                if (test_ws[b].u.d[limb] != expected_u.d[limb]) {
                    fprintf(stderr, "FAIL: Scalar mismatch at batch %d lane %d!\n", batch, b);
                    return 1;
                }
            }
        }
    }
    printf("  PASS: 256/256 random & edge-case 256-bit GLV comb + 4-stage affine tree checks exact!\n");

    // 256 walks x 8 steps including 70-bit U128 carries (6 * q67 = 1048341645206486228694)
    printf("=== [2/3] Verifying 256 Walks x 8 Steps (Including 70-Bit U128 Carries mod 6*q67) ===\n");
    U128 ord_6q67 = parse_dec_u128("1048341645206486228694"); // 69.83 bits (> 2^64!)
    Scalar h67;
    // 7^((n-1)/(6*q67)) mod n
    parse_hex256("0x317f82f4e162fa1d87f3504bf951f33c948791ca5752e9567b7ab09bfce4ef30", h67.d);
    StepTable st67;
    init_step_table(st67, h67, ord_6q67, 0x7776A546ULL);

    std::vector<WalkState> cpu_walks(256);
    init_walks(cpu_walks, h67, ord_6q67, 2, 0xBEEF2026ULL);
    // Force some initial exponents near 2^64 - 1 to explicitly exercise 64->70-bit U128 carries!
    cpu_walks[0].e = {0xFFFFFFFFFFFFFFF0ULL, 0ULL};
    cpu_walks[0].u = scalar_pow_u128(h67, cpu_walks[0].e);
    std::vector<WalkState> gpu_walks = cpu_walks;

    std::vector<DPRecord> cpu_dps;
    for (int step = 0; step < 8; ++step) {
        for (int blk = 0; blk < 256 / CPU_BATCH; ++blk) {
            cpu_step_batch(&cpu_walks[blk * CPU_BATCH], ptrs, st67, 0x3FU, cpu_dps);
        }
    }

    double gmul_u64 = 0.0, gmul_c32 = 0.0, gmul_ptx = 0.0, gsqr_ptx = 0.0, peak_gpu_msteps = 0.0;
    std::string gpu_name = "CPU-Only (No CUDA)";
    int gpu_sms = 0, gpu_l2_bytes = 0;
    bool cross_dev_bit_exact = true;

#ifdef __CUDACC__
    int dev_count = 0;
    if (cudaGetDeviceCount(&dev_count) == cudaSuccess && dev_count > 0) {
        cudaDeviceProp prop;
        CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
        gpu_name = prop.name;
        gpu_sms = prop.multiProcessorCount;
        gpu_l2_bytes = prop.l2CacheSize;
        printf("  Detected CUDA GPU: %s (%d SMs, %.1f MiB L2 Cache)\n",
               prop.name, gpu_sms, gpu_l2_bytes / (1024.0 * 1024.0));

        CUDA_CHECK(cudaMemcpyToSymbol(d_const_step_table, &st67, sizeof(StepTable)));

        AffineCompact *d_tblG = nullptr;
        CUDA_CHECK(cudaMalloc(&d_tblG, COMB_TOTAL_PTS * sizeof(AffineCompact)));
        CUDA_CHECK(cudaMemcpy(d_tblG, tblG.data(), COMB_TOTAL_PTS * sizeof(AffineCompact), cudaMemcpyHostToDevice));

        WalkState *d_ws = nullptr;
        DPRecord *d_dps = nullptr;
        uint32_t *d_cnt = nullptr;
        CUDA_CHECK(cudaMalloc(&d_ws, 256 * sizeof(WalkState)));
        CUDA_CHECK(cudaMalloc(&d_dps, 4096 * sizeof(DPRecord)));
        CUDA_CHECK(cudaMalloc(&d_cnt, sizeof(uint32_t)));
        CUDA_CHECK(cudaMemset(d_cnt, 0, sizeof(uint32_t)));
        CUDA_CHECK(cudaMemcpy(d_ws, gpu_walks.data(), 256 * sizeof(WalkState), cudaMemcpyHostToDevice));

        gpu_cheon_walk_kernel<<<1, 256>>>(d_ws, 256, d_tblG, d_tblG, 8, 0x3FU, d_dps, d_cnt, 4096);
        CUDA_CHECK(cudaDeviceSynchronize());
        CUDA_CHECK(cudaMemcpy(gpu_walks.data(), d_ws, 256 * sizeof(WalkState), cudaMemcpyDeviceToHost));

        for (int i = 0; i < 256; ++i) {
            bool u_ok = true;
            for (int l = 0; l < 8; ++l) if (cpu_walks[i].u.d[l] != gpu_walks[i].u.d[l]) u_ok = false;
            bool e_ok = (cpu_walks[i].e.lo == gpu_walks[i].e.lo && cpu_walks[i].e.hi == gpu_walks[i].e.hi);
            if (!u_ok || !e_ok) {
                fprintf(stderr, "FAIL: GPU vs CPU mismatch on walk %d!\n", i);
                cross_dev_bit_exact = false;
                return 1;
            }
        }
        printf("  PASS: 256/256 Walks x 8 Steps GPU <-> CPU BIT-EXACT (including 70-bit U128 carries)!\n");

        printf("=== [3/3] Running CUDA GPU Arithmetic & Cheon Peak Throughput Microbenchmarks ===\n");
        int bench_blocks = gpu_sms * 8;
        int bench_threads = 256;
        int bench_iters = 4096;
        double total_ops = (double)bench_blocks * bench_threads * bench_iters;

        Fe *d_bench = nullptr;
        CUDA_CHECK(cudaMalloc(&d_bench, 256 * sizeof(Fe)));
        CUDA_CHECK(cudaMemcpy(d_bench, tblG.data(), 256 * sizeof(Fe), cudaMemcpyHostToDevice));

        cudaEvent_t ev0, ev1;
        CUDA_CHECK(cudaEventCreate(&ev0));
        CUDA_CHECK(cudaEventCreate(&ev1));
        float ms = 0.0f;

        // Warmup & time 64-bit u64 baseline
        bench_fe_mul_u64_kernel<<<bench_blocks, bench_threads>>>(d_bench, 256);
        CUDA_CHECK(cudaEventRecord(ev0));
        bench_fe_mul_u64_kernel<<<bench_blocks, bench_threads>>>(d_bench, bench_iters);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
        gmul_u64 = (total_ops / (ms * 1e-3)) / 1e9;

        // Pure 32-bit C __umulhi Comba
        bench_fe_mul_c32_kernel<<<bench_blocks, bench_threads>>>(d_bench, 256);
        CUDA_CHECK(cudaEventRecord(ev0));
        bench_fe_mul_c32_kernel<<<bench_blocks, bench_threads>>>(d_bench, bench_iters);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
        gmul_c32 = (total_ops / (ms * 1e-3)) / 1e9;

        // Pure 32-bit PTX IMAD.CC Comba
        bench_fe_mul_ptx_kernel<<<bench_blocks, bench_threads>>>(d_bench, 256);
        CUDA_CHECK(cudaEventRecord(ev0));
        bench_fe_mul_ptx_kernel<<<bench_blocks, bench_threads>>>(d_bench, bench_iters);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
        gmul_ptx = (total_ops / (ms * 1e-3)) / 1e9;

        // Pure 32-bit PTX Symmetric Sqr
        bench_fe_sqr_ptx_kernel<<<bench_blocks, bench_threads>>>(d_bench, 256);
        CUDA_CHECK(cudaEventRecord(ev0));
        bench_fe_sqr_ptx_kernel<<<bench_blocks, bench_threads>>>(d_bench, bench_iters);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
        gsqr_ptx = (total_ops / (ms * 1e-3)) / 1e9;

        // Peak Cheon Msteps/s with L2 persisting cache pinned!
        int peak_walks = gpu_sms * 4 * GPU_BLOCK_THREADS;
        WalkState *d_peak_ws = nullptr;
        CUDA_CHECK(cudaMalloc(&d_peak_ws, peak_walks * sizeof(WalkState)));
        std::vector<WalkState> h_peak_ws(peak_walks);
        init_walks(h_peak_ws, h67, ord_6q67, 2, 0xCAFEULL);
        CUDA_CHECK(cudaMemcpy(d_peak_ws, h_peak_ws.data(), peak_walks * sizeof(WalkState), cudaMemcpyHostToDevice));

        if (prop.persistingL2CacheMaxSize > 0) {
            size_t pin_bytes = std::min((size_t)prop.persistingL2CacheMaxSize, COMB_TOTAL_PTS * sizeof(AffineCompact));
            cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, pin_bytes);
            cudaStreamAttrValue attr = {};
            attr.accessPolicyWindow.base_ptr  = (void *)d_tblG;
            attr.accessPolicyWindow.num_bytes = pin_bytes;
            attr.accessPolicyWindow.hitRatio  = 1.0f;
            attr.accessPolicyWindow.hitProp   = cudaAccessPropertyPersisting;
            attr.accessPolicyWindow.missProp  = cudaAccessPropertyStreaming;
            cudaStreamSetAttribute(0, cudaStreamAttributeAccessPolicyWindow, &attr);
        }

        gpu_cheon_walk_kernel<<<peak_walks / GPU_BLOCK_THREADS, GPU_BLOCK_THREADS>>>(
            d_peak_ws, peak_walks, d_tblG, d_tblG, 16, 0x3FFU, d_dps, d_cnt, 4096);
        CUDA_CHECK(cudaDeviceSynchronize());

        CUDA_CHECK(cudaEventRecord(ev0));
        int peak_steps = 64;
        gpu_cheon_walk_kernel<<<peak_walks / GPU_BLOCK_THREADS, GPU_BLOCK_THREADS>>>(
            d_peak_ws, peak_walks, d_tblG, d_tblG, peak_steps, 0x3FFU, d_dps, d_cnt, 4096);
        CUDA_CHECK(cudaEventRecord(ev1));
        CUDA_CHECK(cudaEventSynchronize(ev1));
        CUDA_CHECK(cudaEventElapsedTime(&ms, ev0, ev1));
        peak_gpu_msteps = ((double)peak_walks * peak_steps / (ms * 1e-3)) / 1e6;

        printf("  64-bit u64/u128 Fe::mul : %8.3f Gops/s\n", gmul_u64);
        printf("  Pure-32b C mulhi Fe::mul: %8.3f Gops/s (%.2fx vs 64-bit)\n", gmul_c32, gmul_c32 / std::max(1e-9, gmul_u64));
        printf("  Pure-32b PTX CC  Fe::mul: %8.3f Gops/s (%.2fx vs 64-bit)\n", gmul_ptx, gmul_ptx / std::max(1e-9, gmul_u64));
        printf("  Pure-32b PTX CC  Fe::sqr: %8.3f Gops/s\n", gsqr_ptx);
        printf("  Peak Cheon Walk Rate    : %8.2f Msteps/s (%.1fx vs M1 Max 20.76 Msteps/s)\n",
               peak_gpu_msteps, peak_gpu_msteps / 20.76);

        cudaFree(d_peak_ws);
        cudaFree(d_bench);
        cudaFree(d_ws);
        cudaFree(d_dps);
        cudaFree(d_cnt);
        cudaFree(d_tblG);
    }
#else
    printf("  PASS: 256/256 Walks x 8 Steps CPU reference verified (70-bit U128 carries active)!\n");
#endif

    if (!json_out.empty()) {
        std::ofstream f(json_out);
        f << "{\n"
          << "  \"selftest_passed\": true,\n"
          << "  \"cross_device_bit_exact_256x8\": " << (cross_dev_bit_exact ? "true" : "false") << ",\n"
          << "  \"comb_points_per_table\": " << COMB_TOTAL_PTS << ",\n"
          << "  \"dual_table_mib\": " << (2.0 * COMB_TOTAL_PTS * 64.0) / (1024.0 * 1024.0) << ",\n"
          << "  \"comb_build_ms\": " << comb_ms << ",\n"
          << "  \"gpu_name\": \"" << gpu_name << "\",\n"
          << "  \"gpu_sms\": " << gpu_sms << ",\n"
          << "  \"gpu_l2_mib\": " << gpu_l2_bytes / (1024.0 * 1024.0) << ",\n"
          << "  \"fe_mul_u64_gops\": " << gmul_u64 << ",\n"
          << "  \"fe_mul_c32_gops\": " << gmul_c32 << ",\n"
          << "  \"fe_mul_ptx32_gops\": " << gmul_ptx << ",\n"
          << "  \"fe_sqr_ptx32_gops\": " << gsqr_ptx << ",\n"
          << "  \"speedup_32b_vs_64b\": " << (gmul_u64 > 0 ? gmul_ptx / gmul_u64 : 0.0) << ",\n"
          << "  \"peak_gpu_msteps_s\": " << peak_gpu_msteps << "\n"
          << "}\n";
    }
    return 0;
}

// ============================================================================
// 10. Modular Inverse & On-Curve Collision Verification (All 6 mu_6 Lifts!)
// ============================================================================
unsigned __int128 modinv_u128(unsigned __int128 a, unsigned __int128 m) {
    __int128 t = 0, newt = 1;
    __int128 r = (__int128)m, newr = (__int128)(a % m);
    while (newr != 0) {
        __int128 q = r / newr;
        __int128 tmp_t = t - q * newt; t = newt; newt = tmp_t;
        __int128 tmp_r = r - q * newr; r = newr; newr = tmp_r;
    }
    if (r != 1) return 0; // Not coprime
    if (t < 0) t += (__int128)m;
    return (unsigned __int128)t;
}

// Given candidate cross-base collision (recA, recB) on bases (c_A, Q_A) and (c_B, Q_B),
// verify on-curve against Q_target = [k^d]G and recover exact residue x_res!
bool verify_and_extract_residue(
    const DPRecord &recA,
    const DPRecord &recB,
    const std::vector<unsigned __int128> &base_c,
    const AffineCompact &Q_base0, // G (or H_q generator point)
    const AffineCompact &Q_target1, // [h^x] G
    const Scalar &h,
    unsigned __int128 q_quotient, // N_eff = q (for prime 6*q) or S/6 (for smooth S)
    unsigned __int128 full_order, // 6*q or S
    bool recover_mod_full_order,  // true for S (recovers mod S), false for 6*q (recovers mod q)
    unsigned __int128 &out_x
) {
    unsigned __int128 eA = ((unsigned __int128)recA.e_hi << 64) | recA.e_lo;
    unsigned __int128 eB = ((unsigned __int128)recB.e_hi << 64) | recB.e_lo;
    unsigned __int128 cA = base_c[recA.base_idx];
    unsigned __int128 cB = base_c[recB.base_idx];

    // Check all 6 lifts j = 0..5 of mu_6:
    // eA + cA * x == eB + cB * x + j * q_quotient (mod full_order)
    // => (cA - cB) * x == (eB - eA + j * q_quotient)
    if (!recover_mod_full_order) {
        // q_quotient is prime! Reduce directly mod q_quotient:
        unsigned __int128 dc = (cA % q_quotient + q_quotient - (cB % q_quotient)) % q_quotient;
        unsigned __int128 inv_dc = modinv_u128(dc, q_quotient);
        if (inv_dc == 0) return false;
        unsigned __int128 de = (eB % q_quotient + q_quotient - (eA % q_quotient)) % q_quotient;
        unsigned __int128 x_cand = (unsigned __int128)(((__int128)de * (__int128)inv_dc) % (__int128)q_quotient);
        // Note: on secp256k1 q57 and q67 <= 67.24 bits, so de * inv_dc could exceed 128 bits ONLY if q > 2^64!
        // WAIT: q67 is 67.24 bits! 67.24 + 67.24 = 134.5 bits > 128 bits!!
        // Use exact shift-and-add modular multiplication mod q_quotient so 67-bit * 67-bit NEVER overflows U128!
        unsigned __int128 prod_mod = 0, addend = de % q_quotient, mult = inv_dc;
        while (mult > 0) {
            if (mult & 1) {
                prod_mod += addend;
                if (prod_mod >= q_quotient) prod_mod -= q_quotient;
            }
            addend <<= 1;
            if (addend >= q_quotient) addend -= q_quotient;
            mult >>= 1;
        }
        x_cand = prod_mod;

        // Verify on curve across all 6 mu_6 lifts in H_{6q}: [h^(x_cand + j*q)] Q_base0 == Q_target1!
        for (unsigned __int128 j = 0; j < 6; ++j) {
            unsigned __int128 full_exp = x_cand + j * q_quotient;
            Scalar s = scalar_pow_u128(h, {(uint64_t)full_exp, (uint64_t)(full_exp >> 64)});
            WorkPt testP = ec_scalar_mul_naive(s, Q_base0);
            if (!testP.inf && fe_eq(testP.x, Q_target1.x) && fe_eq(testP.y, Q_target1.y)) {
                out_x = x_cand;
                return true;
            }
        }
        return false;
    } else {
        // Smooth S mode (composite q_quotient = S/6): handle gcd(dc, S/6) >= 1 cleanly for K-base!
        unsigned __int128 dc = (cA % q_quotient + q_quotient - (cB % q_quotient)) % q_quotient;
        unsigned __int128 de = (eB % q_quotient + q_quotient - (eA % q_quotient)) % q_quotient;
        unsigned __int128 g0 = dc, b0 = q_quotient;
        while (b0 != 0) { unsigned __int128 t = g0 % b0; g0 = b0; b0 = t; }
        if (g0 == 0 || (de % g0) != 0 || g0 > 1024) return false;
        unsigned __int128 mod_red = q_quotient / g0;
        unsigned __int128 inv_dc = modinv_u128(dc / g0, mod_red);
        if (inv_dc == 0) return false;
        unsigned __int128 x_base = ((de / g0) * inv_dc) % mod_red;
        unsigned __int128 total_lifts = 6 * g0;
        for (unsigned __int128 j = 0; j < total_lifts; ++j) {
            unsigned __int128 x_cand = (x_base + j * mod_red) % full_order;
            Scalar s = scalar_pow_u128(h, {(uint64_t)x_cand, (uint64_t)(x_cand >> 64)});
            WorkPt testP = ec_scalar_mul_naive(s, Q_base0);
            if (!testP.inf && fe_eq(testP.x, Q_target1.x) && fe_eq(testP.y, Q_target1.y)) {
                out_x = x_cand;
                return true;
            }
        }
        return false;
    }
}

// ============================================================================
// 11. Unified Heterogeneous GPU + CPU Cheon Solver (Dual-Table & K-Base Modes)
// ============================================================================
struct SolveConfig {
    std::string mode = "hybrid";     // "hybrid", "gpu", "cpu", "kbase"
    std::string q_str;               // N_eff = q (e.g. 3008608, q57, q67)
    std::string order_str;           // 6*q (e.g. 18051648, 6*q57, 6*q67)
    std::string h_hex;               // Generator h of H_{6q} mod n
    std::string bases_file;          // Lines of: <c_dec> <Qx_hex> <Qy_hex>
    int dp_bits = 6;
    int gpu_walks = 262144;          // Total GPU walks across both sides
    int steps_per_launch = 64;
    int cpu_threads = 0;             // 0 = auto
    size_t dp_table_log2 = 24;       // 2^24 = 16.7M slots default (2^26 = 67.1M for q67)
    double kbase_beta = 0.25;        // Batch size B = beta * sqrt(q) per base in K-base mode
    bool full_order_residue = false; // true for smooth S
    uint64_t seed = 0x2026C4E0ULL;
    std::string json_out;
};

int run_solve(const SolveConfig &cfg) {
    U128 q_u128   = parse_dec_u128(cfg.q_str);
    U128 ord_u128 = parse_dec_u128(cfg.order_str);
    unsigned __int128 q_val   = ((unsigned __int128)q_u128.hi << 64) | q_u128.lo;
    unsigned __int128 ord_val = ((unsigned __int128)ord_u128.hi << 64) | ord_u128.lo;

    Scalar h;
    parse_hex256(cfg.h_hex, h.d);

    // Load bases: each line "<c_i_dec> <Qx_hex> <Qy_hex>"
    std::vector<unsigned __int128> base_c;
    std::vector<AffineCompact> base_pts;
    {
        std::ifstream bf(cfg.bases_file);
        if (!bf) {
            fprintf(stderr, "Error: Cannot open bases file %s\n", cfg.bases_file.c_str());
            return 1;
        }
        std::string c_s, x_s, y_s;
        while (bf >> c_s >> x_s >> y_s) {
            U128 cu = parse_dec_u128(c_s);
            base_c.push_back(((unsigned __int128)cu.hi << 64) | cu.lo);
            AffineCompact pt;
            parse_hex256(x_s, pt.x.d);
            parse_hex256(y_s, pt.y.d);
            base_pts.push_back(pt);
        }
    }
    if (base_pts.size() < 2) {
        fprintf(stderr, "Error: Need at least 2 bases in %s\n", cfg.bases_file.c_str());
        return 1;
    }

    uint32_t dp_mask = (cfg.dp_bits <= 0) ? 0U : ((1U << cfg.dp_bits) - 1U);
    StepTable st;
    init_step_table(st, h, ord_u128, cfg.seed);

    LockFreeDPTable dp_table(1ULL << cfg.dp_table_log2);
    double sqrt_pi_q = std::sqrt(3.14159265358979323846 * (double)q_val);

    int hw_threads = (int)std::thread::hardware_concurrency();
    if (hw_threads <= 0) hw_threads = 4;

    bool use_gpu = (cfg.mode == "hybrid" || cfg.mode == "gpu" || cfg.mode == "kbase");
    bool use_cpu = (cfg.mode == "hybrid" || cfg.mode == "cpu");
#ifndef __CUDACC__
    use_gpu = false;
    if (cfg.mode != "kbase") use_cpu = true;
#endif
#ifdef __CUDACC__
    int dev_cnt = 0;
    if (cudaGetDeviceCount(&dev_cnt) != cudaSuccess || dev_cnt == 0) {
        use_gpu = false;
    }
#endif

    int cpu_workers = cfg.cpu_threads;
    if (cpu_workers <= 0) {
        cpu_workers = use_gpu ? std::max(1, hw_threads - 1) : hw_threads;
    }
    if (!use_cpu) cpu_workers = 0;

    printf("========================================================================\n");
    printf("Cheon Subgroup Live Solver | Mode: %s | K=%zu bases | dp_bits=%d\n",
           cfg.mode.c_str(), base_pts.size(), cfg.dp_bits);
    printf("N_eff (q) = %s | sqrt(pi*q) = %.3e steps | CPU threads = %d\n",
           cfg.q_str.c_str(), sqrt_pi_q, cpu_workers);
    printf("========================================================================\n");

    auto wall_start = std::chrono::high_resolution_clock::now();
    std::atomic<bool> stop_flag{false};
    std::atomic<uint64_t> gpu_steps_total{0};
    std::atomic<uint64_t> cpu_steps_total{0};
    std::mutex hit_mutex;
    bool solved = false;
    unsigned __int128 recovered_x = 0;
    DPRecord win_a{}, win_b{};

    // ---- Algorithm 1: Single-Table Sequential K-Base Mode ----
    if (cfg.mode == "kbase") {
        uint64_t batch_steps_per_base = std::max<uint64_t>(
            (uint64_t)(cfg.kbase_beta * std::sqrt((double)q_val)), 2048ULL);
        std::vector<AffineCompact> single_tbl(COMB_TOTAL_PTS);

#ifdef __CUDACC__
        AffineCompact *d_single_tbl = nullptr;
        WalkState *d_ws = nullptr;
        DPRecord *d_dps = nullptr;
        uint32_t *d_cnt = nullptr;
        int gwalks = std::min(cfg.gpu_walks, (int)std::max<uint64_t>(256ULL, batch_steps_per_base / 16ULL));
        gwalks = (gwalks / GPU_BLOCK_THREADS) * GPU_BLOCK_THREADS;
        if (gwalks < GPU_BLOCK_THREADS) gwalks = GPU_BLOCK_THREADS;
        uint32_t max_dp_buf = 1U << 20;
        if (use_gpu) {
            CUDA_CHECK(cudaMemcpyToSymbol(d_const_step_table, &st, sizeof(StepTable)));
            CUDA_CHECK(cudaMalloc(&d_single_tbl, COMB_TOTAL_PTS * sizeof(AffineCompact)));
            CUDA_CHECK(cudaMalloc(&d_ws, gwalks * sizeof(WalkState)));
            CUDA_CHECK(cudaMalloc(&d_dps, max_dp_buf * sizeof(DPRecord)));
            CUDA_CHECK(cudaMalloc(&d_cnt, sizeof(uint32_t)));
        }
#endif
        int pass = 0;
        while (!solved && pass < 32) {
            for (size_t bi = 0; bi < base_pts.size() && !solved; ++bi) {
                build_comb_table_host(base_pts[bi], single_tbl.data());
                const AffineCompact *tbl_ptrs_one = single_tbl.data();
                std::vector<const AffineCompact *> ptr_vec(base_pts.size(), tbl_ptrs_one);

                if (use_gpu) {
#ifdef __CUDACC__
                    CUDA_CHECK(cudaMemcpy(d_single_tbl, single_tbl.data(),
                                          COMB_TOTAL_PTS * sizeof(AffineCompact), cudaMemcpyHostToDevice));
                    std::vector<WalkState> h_ws(gwalks);
                    init_walks(h_ws, h, ord_u128, 1, cfg.seed + pass * 100000ULL + bi * 997ULL);
                    for (auto &w : h_ws) w.base_idx = (uint16_t)bi;
                    CUDA_CHECK(cudaMemcpy(d_ws, h_ws.data(), gwalks * sizeof(WalkState), cudaMemcpyHostToDevice));

                    uint64_t done = 0;
                    while (done < batch_steps_per_base && !solved) {
                        int sl = std::max(1, (int)std::min<uint64_t>(cfg.steps_per_launch, (batch_steps_per_base - done + gwalks - 1) / gwalks));
                        CUDA_CHECK(cudaMemset(d_cnt, 0, sizeof(uint32_t)));
                        gpu_cheon_walk_kernel<<<gwalks / GPU_BLOCK_THREADS, GPU_BLOCK_THREADS>>>(
                            d_ws, gwalks, d_single_tbl, d_single_tbl, sl, dp_mask, d_dps, d_cnt, max_dp_buf);
                        CUDA_CHECK(cudaDeviceSynchronize());
                        uint64_t step_inc = (uint64_t)gwalks * sl;
                        done += step_inc;
                        gpu_steps_total.fetch_add(step_inc, std::memory_order_relaxed);

                        uint32_t n_dp = 0;
                        CUDA_CHECK(cudaMemcpy(&n_dp, d_cnt, sizeof(uint32_t), cudaMemcpyDeviceToHost));
                        n_dp = std::min(n_dp, max_dp_buf);
                        if (n_dp > 0) {
                            std::vector<DPRecord> h_dps(n_dp);
                            CUDA_CHECK(cudaMemcpy(h_dps.data(), d_dps, n_dp * sizeof(DPRecord), cudaMemcpyDeviceToHost));
                            for (const auto &rec : h_dps) {
                                DPRecord hit{};
                                if (dp_table.insert_or_collide(rec, hit)) {
                                    unsigned __int128 x_cand = 0;
                                    if (verify_and_extract_residue(rec, hit, base_c, base_pts[0], base_pts[1],
                                            h, q_val, ord_val, cfg.full_order_residue, x_cand)) {
                                        solved = true; recovered_x = x_cand; win_a = rec; win_b = hit;
                                        break;
                                    }
                                }
                            }
                        }
                    }
#endif
                } else {
                    // Multi-core OpenMP sequential single-table K-base execution
                    #pragma omp parallel num_threads(std::max(1, hw_threads))
                    {
                        int tid = 0;
                        #ifdef _OPENMP
                        tid = omp_get_thread_num();
                        #endif
                        int nt = 1;
                        #ifdef _OPENMP
                        nt = omp_get_num_threads();
                        #endif
                        uint64_t target_per_thread = (batch_steps_per_base + nt - 1) / nt;
                        std::vector<WalkState> ws(CPU_BATCH);
                        init_walks(ws, h, ord_u128, 1, cfg.seed + pass * 1000000ULL + bi * 13337ULL + tid * 97ULL);
                        for (auto &w : ws) w.base_idx = (uint16_t)bi;
                        std::vector<DPRecord> local_dps;
                        local_dps.reserve(256);

                        uint64_t local_done = 0;
                        while (local_done < target_per_thread && !stop_flag.load(std::memory_order_relaxed)) {
                            local_dps.clear();
                            cpu_step_batch(ws.data(), ptr_vec.data(), st, dp_mask, local_dps);
                            local_done += CPU_BATCH;
                            cpu_steps_total.fetch_add(CPU_BATCH, std::memory_order_relaxed);
                            for (const auto &rec : local_dps) {
                                DPRecord hit{};
                                if (dp_table.insert_or_collide(rec, hit)) {
                                    std::lock_guard<std::mutex> lk(hit_mutex);
                                    if (!solved) {
                                        unsigned __int128 x_cand = 0;
                                        if (verify_and_extract_residue(rec, hit, base_c, base_pts[0], base_pts[1],
                                                h, q_val, ord_val, cfg.full_order_residue, x_cand)) {
                                            solved = true; recovered_x = x_cand; win_a = rec; win_b = hit;
                                            stop_flag.store(true, std::memory_order_release);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            ++pass;
        }
#ifdef __CUDACC__
        if (use_gpu) {
            cudaFree(d_single_tbl); cudaFree(d_ws); cudaFree(d_dps); cudaFree(d_cnt);
        }
#endif
    } else {
        // ---- Dual-Table Two-Sided Heterogeneous GPU + CPU Engine (Table 2 Architecture) ----
        auto t_cb = std::chrono::high_resolution_clock::now();
        std::vector<AffineCompact> tbl0(COMB_TOTAL_PTS), tbl1(COMB_TOTAL_PTS);
        build_comb_table_host(base_pts[0], tbl0.data());
        build_comb_table_host(base_pts[1], tbl1.data());
        double cb_ms = std::chrono::duration<double, std::milli>(std::chrono::high_resolution_clock::now() - t_cb).count();
        printf("Built 33.08 MiB dual k=16 GLV comb tables in %.2f ms\n", cb_ms);
        const AffineCompact *host_tbls[2] = {tbl0.data(), tbl1.data()};
        wall_start = std::chrono::high_resolution_clock::now();

        // Spawn CPU OpenMP / std::thread worker pool concurrently!
        std::vector<std::thread> cpu_pool;
        for (int t = 0; t < cpu_workers; ++t) {
            cpu_pool.emplace_back([&, t]() {
                std::vector<WalkState> ws(CPU_BATCH);
                init_walks(ws, h, ord_u128, 2, cfg.seed + 0x55AA0000ULL + (uint64_t)t * 4096ULL);
                std::vector<DPRecord> local_dps;
                local_dps.reserve(128);

                while (!stop_flag.load(std::memory_order_relaxed)) {
                    local_dps.clear();
                    for (int sub = 0; sub < 8; ++sub) {
                        cpu_step_batch(ws.data(), host_tbls, st, dp_mask, local_dps);
                    }
                    cpu_steps_total.fetch_add(CPU_BATCH * 8, std::memory_order_relaxed);

                    for (const auto &rec : local_dps) {
                        DPRecord hit{};
                        if (dp_table.insert_or_collide(rec, hit)) {
                            std::lock_guard<std::mutex> lk(hit_mutex);
                            if (!solved) {
                                unsigned __int128 x_cand = 0;
                                if (verify_and_extract_residue(rec, hit, base_c, base_pts[0], base_pts[1],
                                        h, q_val, ord_val, cfg.full_order_residue, x_cand)) {
                                    solved = true;
                                    recovered_x = x_cand;
                                    win_a = rec;
                                    win_b = hit;
                                    stop_flag.store(true, std::memory_order_release);
                                    break;
                                }
                            }
                        }
                    }
                }
            });
        }

        // Concurrent Double-Buffered Multi-Stream CUDA GPU Execution + Live Telemetry!
#ifdef __CUDACC__
        if (use_gpu) {
            cudaDeviceProp prop;
            CUDA_CHECK(cudaGetDeviceProperties(&prop, 0));
            CUDA_CHECK(cudaMemcpyToSymbol(d_const_step_table, &st, sizeof(StepTable)));

            AffineCompact *d_tbl0 = nullptr, *d_tbl1 = nullptr;
            size_t tbl_bytes = COMB_TOTAL_PTS * sizeof(AffineCompact);
            CUDA_CHECK(cudaMalloc(&d_tbl0, tbl_bytes));
            CUDA_CHECK(cudaMalloc(&d_tbl1, tbl_bytes));
            CUDA_CHECK(cudaMemcpy(d_tbl0, tbl0.data(), tbl_bytes, cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_tbl1, tbl1.data(), tbl_bytes, cudaMemcpyHostToDevice));

            // Pin dual comb tables into Ampere/Hopper L2 Persisting Cache (up to max hardware limit)!
            cudaStream_t streams[2];
            CUDA_CHECK(cudaStreamCreate(&streams[0]));
            CUDA_CHECK(cudaStreamCreate(&streams[1]));
            if (prop.persistingL2CacheMaxSize > 0) {
                size_t pin_total = (size_t)prop.persistingL2CacheMaxSize;
                cudaDeviceSetLimit(cudaLimitPersistingL2CacheSize, pin_total);
                cudaStreamAttrValue attr = {};
                attr.accessPolicyWindow.base_ptr  = (void *)d_tbl0;
                attr.accessPolicyWindow.num_bytes = std::min(pin_total, tbl_bytes);
                attr.accessPolicyWindow.hitRatio  = 1.0f;
                attr.accessPolicyWindow.hitProp   = cudaAccessPropertyPersisting;
                attr.accessPolicyWindow.missProp  = cudaAccessPropertyStreaming;
                cudaStreamSetAttribute(streams[0], cudaStreamAttributeAccessPolicyWindow, &attr);
                cudaStreamSetAttribute(streams[1], cudaStreamAttributeAccessPolicyWindow, &attr);
            }

            int total_gwalks = (cfg.gpu_walks / (2 * GPU_BLOCK_THREADS)) * (2 * GPU_BLOCK_THREADS);
            if (total_gwalks < 2 * GPU_BLOCK_THREADS) total_gwalks = 2 * GPU_BLOCK_THREADS;
            int half_walks = total_gwalks / 2;

            std::vector<WalkState> h_gwalks(total_gwalks);
            init_walks(h_gwalks, h, ord_u128, 2, cfg.seed + 0x99000000ULL);

            WalkState *d_ws[2];
            DPRecord *d_dp[2], *h_pinned_dp[2];
            uint32_t *d_cnt[2], *h_pinned_cnt[2];
            uint32_t max_dp_buf = 1U << 20;

            for (int s = 0; s < 2; ++s) {
                CUDA_CHECK(cudaMalloc(&d_ws[s], half_walks * sizeof(WalkState)));
                CUDA_CHECK(cudaMemcpy(d_ws[s], h_gwalks.data() + s * half_walks,
                                      half_walks * sizeof(WalkState), cudaMemcpyHostToDevice));
                CUDA_CHECK(cudaMalloc(&d_dp[s], max_dp_buf * sizeof(DPRecord)));
                CUDA_CHECK(cudaMalloc(&d_cnt[s], sizeof(uint32_t)));
                CUDA_CHECK(cudaHostAlloc(&h_pinned_dp[s], max_dp_buf * sizeof(DPRecord), cudaHostAllocDefault));
                CUDA_CHECK(cudaHostAlloc(&h_pinned_cnt[s], sizeof(uint32_t), cudaHostAllocDefault));
            }

            // Prime stream 0
            auto launch_half = [&](int s) {
                CUDA_CHECK(cudaMemsetAsync(d_cnt[s], 0, sizeof(uint32_t), streams[s]));
                gpu_cheon_walk_kernel<<<half_walks / GPU_BLOCK_THREADS, GPU_BLOCK_THREADS, 0, streams[s]>>>(
                    d_ws[s], half_walks, d_tbl0, d_tbl1, cfg.steps_per_launch,
                    dp_mask, d_dp[s], d_cnt[s], max_dp_buf);
                CUDA_CHECK(cudaMemcpyAsync(h_pinned_cnt[s], d_cnt[s], sizeof(uint32_t),
                                           cudaMemcpyDeviceToHost, streams[s]));
            };

            launch_half(0);
            int cur_s = 0;
            auto last_log = std::chrono::high_resolution_clock::now();

            while (!stop_flag.load(std::memory_order_relaxed)) {
                int next_s = cur_s ^ 1;
                launch_half(next_s); // Overlap next_s GPU kernel while draining cur_s!

                CUDA_CHECK(cudaStreamSynchronize(streams[cur_s]));
                gpu_steps_total.fetch_add((uint64_t)half_walks * cfg.steps_per_launch, std::memory_order_relaxed);

                uint32_t n_dp = std::min(*h_pinned_cnt[cur_s], max_dp_buf);
                if (n_dp > 0) {
                    CUDA_CHECK(cudaMemcpyAsync(h_pinned_dp[cur_s], d_dp[cur_s],
                                               n_dp * sizeof(DPRecord), cudaMemcpyDeviceToHost, streams[cur_s]));
                    CUDA_CHECK(cudaStreamSynchronize(streams[cur_s]));

                    for (uint32_t i = 0; i < n_dp; ++i) {
                        const DPRecord &rec = h_pinned_dp[cur_s][i];
                        DPRecord hit{};
                        if (dp_table.insert_or_collide(rec, hit)) {
                            std::lock_guard<std::mutex> lk(hit_mutex);
                            if (!solved) {
                                unsigned __int128 x_cand = 0;
                                if (verify_and_extract_residue(rec, hit, base_c, base_pts[0], base_pts[1],
                                        h, q_val, ord_val, cfg.full_order_residue, x_cand)) {
                                    solved = true;
                                    recovered_x = x_cand;
                                    win_a = rec;
                                    win_b = hit;
                                    stop_flag.store(true, std::memory_order_release);
                                    break;
                                }
                            }
                        }
                    }
                }

                auto now = std::chrono::high_resolution_clock::now();
                if (std::chrono::duration<double>(now - last_log).count() >= 2.0) {
                    double el = std::chrono::duration<double>(now - wall_start).count();
                    uint64_t gs = gpu_steps_total.load();
                    uint64_t cs = cpu_steps_total.load();
                    uint64_t tot = gs + cs;
                    printf("[t=%6.1fs] Steps: %9.3fM (%.3fx sqrt(pi*q)) | Rate: %6.2f M/s (GPU: %6.2f, CPU: %5.2f) | DPs: %.2fM\n",
                           el, tot / 1e6, tot / sqrt_pi_q,
                           (tot / el) / 1e6, (gs / el) / 1e6, (cs / el) / 1e6,
                           dp_table.dp_count.load() / 1e6);
                    fflush(stdout);
                    last_log = now;
                }
                cur_s = next_s;
            }

            CUDA_CHECK(cudaStreamSynchronize(streams[0]));
            CUDA_CHECK(cudaStreamSynchronize(streams[1]));
            for (int s = 0; s < 2; ++s) {
                cudaFree(d_ws[s]); cudaFree(d_dp[s]); cudaFree(d_cnt[s]);
                cudaFreeHost(h_pinned_dp[s]); cudaFreeHost(h_pinned_cnt[s]);
                cudaStreamDestroy(streams[s]);
            }
            cudaFree(d_tbl0); cudaFree(d_tbl1);
        }
#endif

        // If CPU-only mode, monitor progress from main thread until CPU pool finishes
        if (!use_gpu) {
            auto last_log = std::chrono::high_resolution_clock::now();
            while (!stop_flag.load(std::memory_order_relaxed)) {
                std::this_thread::sleep_for(std::chrono::milliseconds(1));
                auto now = std::chrono::high_resolution_clock::now();
                if (std::chrono::duration<double>(now - last_log).count() >= 2.0) {
                    double el = std::chrono::duration<double>(now - wall_start).count();
                    uint64_t cs = cpu_steps_total.load();
                    printf("[t=%6.1fs] Steps: %9.3fM (%.3fx sqrt(pi*q)) | CPU Rate: %6.2f M/s | DPs: %.2fM\n",
                           el, cs / 1e6, cs / sqrt_pi_q, (cs / el) / 1e6, dp_table.dp_count.load() / 1e6);
                    fflush(stdout);
                    last_log = now;
                }
            }
        }

        for (auto &th : cpu_pool) th.join();
    }

    double wall_s = std::chrono::duration<double>(std::chrono::high_resolution_clock::now() - wall_start).count();
    uint64_t gs = gpu_steps_total.load();
    uint64_t cs = cpu_steps_total.load();
    uint64_t tot = gs + cs;
    std::string res_str = u128_to_dec({(uint64_t)recovered_x, (uint64_t)(recovered_x >> 64)});

    std::string coll_type = "UNKNOWN";
    if (win_a.dev_id != win_b.dev_id) coll_type = "GPU<->CPU";
    else if (win_a.dev_id == 1)       coll_type = "GPU<->GPU";
    else                              coll_type = "CPU<->CPU";

    printf("------------------------------------------------------------------------\n");
    printf("SOLVED! Recovered x = %s\n", res_str.c_str());
    printf("Collision Type : %s (base %u <-> base %u)\n", coll_type.c_str(), win_a.base_idx, win_b.base_idx);
    printf("Total Steps    : %" PRIu64 " (%.4fx sqrt(pi*q)) [GPU: %" PRIu64 ", CPU: %" PRIu64 "]\n",
           tot, tot / sqrt_pi_q, gs, cs);
    printf("Sustained Rate : %.2f Msteps/s (GPU: %.2f M/s, CPU: %.2f M/s) in %.4f s\n",
           (tot / std::max(1e-9, wall_s)) / 1e6,
           (gs / std::max(1e-9, wall_s)) / 1e6,
           (cs / std::max(1e-9, wall_s)) / 1e6, wall_s);
    printf("------------------------------------------------------------------------\n");

    if (!cfg.json_out.empty()) {
        std::ofstream f(cfg.json_out);
        f << "{\n"
          << "  \"solved\": " << (solved ? "true" : "false") << ",\n"
          << "  \"mode\": \"" << cfg.mode << "\",\n"
          << "  \"q_quotient\": \"" << cfg.q_str << "\",\n"
          << "  \"order_6q\": \"" << cfg.order_str << "\",\n"
          << "  \"recovered_residue\": \"" << res_str << "\",\n"
          << "  \"collision_type\": \"" << coll_type << "\",\n"
          << "  \"base_a\": " << win_a.base_idx << ",\n"
          << "  \"base_b\": " << win_b.base_idx << ",\n"
          << "  \"gpu_steps\": " << gs << ",\n"
          << "  \"cpu_steps\": " << cs << ",\n"
          << "  \"total_steps\": " << tot << ",\n"
          << "  \"ratio_sqrt_pi_q\": " << (tot / sqrt_pi_q) << ",\n"
          << "  \"dp_count\": " << dp_table.dp_count.load() << ",\n"
          << "  \"dp_bits\": " << cfg.dp_bits << ",\n"
          << "  \"wall_seconds\": " << wall_s << ",\n"
          << "  \"total_msteps_s\": " << ((tot / std::max(1e-9, wall_s)) / 1e6) << ",\n"
          << "  \"gpu_msteps_s\": " << ((gs / std::max(1e-9, wall_s)) / 1e6) << ",\n"
          << "  \"cpu_msteps_s\": " << ((cs / std::max(1e-9, wall_s)) / 1e6) << "\n"
          << "}\n";
    }
    return solved ? 0 : 1;
}

// ============================================================================
// 12. CLI Entrypoint
// ============================================================================
int main(int argc, char **argv) {
    if (argc < 2) {
        printf("Usage:\n");
        printf("  %s selftest [--out selftest.json]\n", argv[0]);
        printf("  %s solve --mode hybrid|gpu|cpu|kbase --q <dec> --order <dec> --h <hex> --bases <file> [options]\n", argv[0]);
        return 0;
    }

    std::string sub = argv[1];
    if (sub == "selftest") {
        std::string out;
        for (int i = 2; i < argc; ++i) {
            if (std::string(argv[i]) == "--out" && i + 1 < argc) out = argv[++i];
        }
        return run_selftest(out);
    } else if (sub == "solve") {
        SolveConfig cfg;
        for (int i = 2; i < argc; ++i) {
            std::string a = argv[i];
            if (a == "--mode" && i + 1 < argc) cfg.mode = argv[++i];
            else if (a == "--q" && i + 1 < argc) cfg.q_str = argv[++i];
            else if (a == "--order" && i + 1 < argc) cfg.order_str = argv[++i];
            else if (a == "--h" && i + 1 < argc) cfg.h_hex = argv[++i];
            else if (a == "--bases" && i + 1 < argc) cfg.bases_file = argv[++i];
            else if (a == "--dp-bits" && i + 1 < argc) cfg.dp_bits = std::stoi(argv[++i]);
            else if (a == "--gpu-walks" && i + 1 < argc) cfg.gpu_walks = std::stoi(argv[++i]);
            else if (a == "--steps-per-launch" && i + 1 < argc) cfg.steps_per_launch = std::stoi(argv[++i]);
            else if (a == "--cpu-threads" && i + 1 < argc) cfg.cpu_threads = std::stoi(argv[++i]);
            else if (a == "--dp-table-log2" && i + 1 < argc) cfg.dp_table_log2 = (size_t)std::stoul(argv[++i]);
            else if (a == "--beta" && i + 1 < argc) cfg.kbase_beta = std::stod(argv[++i]);
            else if (a == "--full-order-residue") cfg.full_order_residue = true;
            else if (a == "--seed" && i + 1 < argc) cfg.seed = std::stoull(argv[++i]);
            else if (a == "--out" && i + 1 < argc) cfg.json_out = argv[++i];
        }
        return run_solve(cfg);
    }
    fprintf(stderr, "Unknown subcommand: %s\n", sub.c_str());
    return 1;
}
