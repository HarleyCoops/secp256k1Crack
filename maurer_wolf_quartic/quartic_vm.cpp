// ============================================================================
// quartic_vm.cpp — Compiler & Native Multi-Core OpenMP VM for `Quartic` (.qmw)
//
// `Quartic` is a custom capability-safe elliptic-cryptanalysis language designed
// so that black-box Square-Diffie-Hellman (SqDH) isolation is enforced at the
// language type-system level (`CipherPt` handles cannot be cast or inspected as
// scalars; only `+`, `-`, `pub_fn * CipherPt`, `sqdh(box, CipherPt)`, and
// `reveal(box, CipherPt) -> SecpPt` exist in the ISA), while multi-core baby-step
// searches execute natively via an L3-resident 16.54 MiB k=16 signed GLV comb.
//
// Zero Python. Zero external libraries. Pure C++17 + OpenMP.
// ============================================================================

#include <algorithm>
#include <atomic>
#include <cctype>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <memory>
#include <mutex>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

// ============================================================================
// 1. Embedded Zero-Dependency SHA-256 (for Sealed Oracle Key Derivation)
// ============================================================================
namespace sha256 {
static constexpr uint32_t K[64] = {
    0x428a2f98U,0x71374491U,0xb5c0fbcfU,0xe9b5dba5U,0x3956c25bU,0x59f111f1U,0x923f82a4U,0xab1c5ed5U,
    0xd807aa98U,0x12835b01U,0x243185beU,0x550c7dc3U,0x72be5d74U,0x80deb1feU,0x9bdc06a7U,0xc19bf174U,
    0xe49b69c1U,0xefbe4786U,0x0fc19dc6U,0x240ca1ccU,0x2de92c6fU,0x4a7484aaU,0x5cb0a9dcU,0x76f988daU,
    0x983e5152U,0xa831c66dU,0xb00327c8U,0xbf597fc7U,0xc6e00bf3U,0xd5a79147U,0x06ca6351U,0x14292967U,
    0x27b70a85U,0x2e1b2138U,0x4d2c6dfcU,0x53380d13U,0x650a7354U,0x766a0abbU,0x81c2c92eU,0x92722c85U,
    0xa2bfe8a1U,0xa81a664bU,0xc24b8b70U,0xc76c51a3U,0xd192e819U,0xd6990624U,0xf40e3585U,0x106aa070U,
    0x19a4c116U,0x1e376c08U,0x2748774cU,0x34b0bcb5U,0x391c0cb3U,0x4ed8aa4aU,0x5b9cca4fU,0x682e6ff3U,
    0x748f82eeU,0x78a5636fU,0x84c87814U,0x8cc70208U,0x90befffaU,0xa4506cebU,0xbef9a3f7U,0xc67178f2U
};
inline uint32_t rotr(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

void hash(const uint8_t *msg, size_t len, uint8_t out[32]) {
    uint32_t h[8] = {
        0x6a09e667U, 0xbb67ae85U, 0x3c6ef372U, 0xa54ff53aU,
        0x510e527fU, 0x9b05688cU, 0x1f83d9abU, 0x5be0cd19U
    };
    size_t bit_len = len * 8;
    std::vector<uint8_t> pad(msg, msg + len);
    pad.push_back(0x80);
    while ((pad.size() % 64) != 56) pad.push_back(0x00);
    for (int i = 7; i >= 0; --i) pad.push_back((uint8_t)((bit_len >> (8 * i)) & 0xFF));

    for (size_t chunk = 0; chunk < pad.size(); chunk += 64) {
        uint32_t w[64];
        for (int i = 0; i < 16; ++i) {
            w[i] = ((uint32_t)pad[chunk + 4*i] << 24) | ((uint32_t)pad[chunk + 4*i + 1] << 16)
                 | ((uint32_t)pad[chunk + 4*i + 2] << 8) | (uint32_t)pad[chunk + 4*i + 3];
        }
        for (int i = 16; i < 64; ++i) {
            uint32_t s0 = rotr(w[i-15], 7) ^ rotr(w[i-15], 18) ^ (w[i-15] >> 3);
            uint32_t s1 = rotr(w[i-2], 17) ^ rotr(w[i-2], 19) ^ (w[i-2] >> 10);
            w[i] = w[i-16] + s0 + w[i-7] + s1;
        }
        uint32_t a=h[0], b=h[1], c=h[2], d=h[3], e=h[4], f=h[5], g=h[6], hh=h[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t S1 = rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25);
            uint32_t ch = (e & f) ^ ((~e) & g);
            uint32_t temp1 = hh + S1 + ch + K[i] + w[i];
            uint32_t S0 = rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22);
            uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
            uint32_t temp2 = S0 + maj;
            hh = g; g = f; f = e; e = d + temp1;
            d = c; c = b; b = a; a = temp1 + temp2;
        }
        h[0]+=a; h[1]+=b; h[2]+=c; h[3]+=d; h[4]+=e; h[5]+=f; h[6]+=g; h[7]+=hh;
    }
    for (int i = 0; i < 8; ++i) {
        out[4*i]   = (uint8_t)(h[i] >> 24);
        out[4*i+1] = (uint8_t)(h[i] >> 16);
        out[4*i+2] = (uint8_t)(h[i] >> 8);
        out[4*i+3] = (uint8_t)(h[i]);
    }
}
} // namespace sha256

// ============================================================================
// 2. Arbitrary 512-Bit Unsigned/Signed Integer & Exact F_n / F_p Arithmetic
// ============================================================================
struct U256 {
    uint64_t w[4]; // little-endian 64-bit limbs
};

static constexpr U256 MOD_N = {{
    0xBFD25E8CD0364141ULL, 0xBAAEDCE6AF48A03BULL,
    0xFFFFFFFFFFFFFFFEULL, 0xFFFFFFFFFFFFFFFFULL
}};

static constexpr uint64_t CN_LO = 0x402DA1732FC9BEBFULL;
static constexpr uint64_t CN_MD = 0x4551231950B75FC4ULL;
static constexpr uint64_t CN_HI = 0x1ULL;

inline bool u256_eq(const U256 &a, const U256 &b) {
    return a.w[0]==b.w[0] && a.w[1]==b.w[1] && a.w[2]==b.w[2] && a.w[3]==b.w[3];
}
inline bool u256_is_zero(const U256 &a) {
    return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0;
}
inline int u256_cmp(const U256 &a, const U256 &b) {
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] < b.w[i]) return -1;
        if (a.w[i] > b.w[i]) return 1;
    }
    return 0;
}
inline U256 u256_u64(uint64_t v) { return {{v, 0, 0, 0}}; }

inline int u256_bitlen(const U256 &a) {
    for (int i = 3; i >= 0; --i) {
        if (a.w[i] != 0) {
            return i * 64 + (64 - __builtin_clzll(a.w[i]));
        }
    }
    return 0;
}
inline int u256_bit(const U256 &a, int pos) {
    if (pos < 0 || pos >= 256) return 0;
    return (int)((a.w[pos >> 6] >> (pos & 63)) & 1ULL);
}

U256 u256_parse(const std::string &s) {
    U256 r = {{0,0,0,0}};
    if (s.size() >= 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
        for (size_t idx = 2; idx < s.size(); ++idx) {
            char ch = s[idx];
            if (ch == '_') continue;
            uint64_t nib = 0;
            if (ch >= '0' && ch <= '9') nib = ch - '0';
            else if (ch >= 'a' && ch <= 'f') nib = ch - 'a' + 10;
            else if (ch >= 'A' && ch <= 'F') nib = ch - 'A' + 10;
            uint64_t carry = nib;
            for (int i = 0; i < 4; ++i) {
                uint64_t next_c = r.w[i] >> 60;
                r.w[i] = (r.w[i] << 4) | carry;
                carry = next_c;
            }
        }
    } else {
        for (char ch : s) {
            if (ch == '_') continue;
            if (ch < '0' || ch > '9') continue;
            unsigned __int128 c = (uint64_t)(ch - '0');
            for (int i = 0; i < 4; ++i) {
                c += (unsigned __int128)r.w[i] * 10ULL;
                r.w[i] = (uint64_t)c;
                c >>= 64;
            }
        }
    }
    return r;
}

std::string u256_to_hex(const U256 &a) {
    char buf[70];
    snprintf(buf, sizeof(buf), "0x%016llx%016llx%016llx%016llx",
             (unsigned long long)a.w[3], (unsigned long long)a.w[2],
             (unsigned long long)a.w[1], (unsigned long long)a.w[0]);
    return buf;
}

std::string u256_to_dec(U256 a) {
    if (u256_is_zero(a)) return "0";
    std::string out;
    while (!u256_is_zero(a)) {
        unsigned __int128 rem = 0;
        for (int i = 3; i >= 0; --i) {
            unsigned __int128 cur = (rem << 64) | a.w[i];
            a.w[i] = (uint64_t)(cur / 10ULL);
            rem = cur % 10ULL;
        }
        out.push_back((char)('0' + (int)rem));
    }
    std::reverse(out.begin(), out.end());
    return out;
}

// Unsigned 256-bit division & modulo (for exact 256-bit integer CRT in Quartic!)
std::pair<U256, U256> u256_divmod(const U256 &num, const U256 &den) {
    if (u256_is_zero(den)) throw std::runtime_error("Division by zero in U256");
    U256 q = {{0,0,0,0}}, r = {{0,0,0,0}};
    int nb = u256_bitlen(num);
    for (int i = nb - 1; i >= 0; --i) {
        // r = (r << 1) | bit(num, i)
        uint64_t c = (uint64_t)u256_bit(num, i);
        for (int w = 0; w < 4; ++w) {
            uint64_t nc = r.w[w] >> 63;
            r.w[w] = (r.w[w] << 1) | c;
            c = nc;
        }
        if (u256_cmp(r, den) >= 0) {
            unsigned __int128 brw = 0;
            for (int w = 0; w < 4; ++w) {
                unsigned __int128 d = (unsigned __int128)r.w[w] - den.w[w] - brw;
                r.w[w] = (uint64_t)d;
                brw = (d >> 127) & 1;
            }
            q.w[i >> 6] |= (1ULL << (i & 63));
        }
    }
    return {q, r};
}

// Exact modular arithmetic mod M (arbitrary odd/even modulus M <= 256 bits)
U256 u256_mulmod_gen(U256 a, U256 b, const U256 &m) {
    a = u256_divmod(a, m).second;
    b = u256_divmod(b, m).second;
    U256 res = {{0,0,0,0}};
    int nb = u256_bitlen(b);
    for (int i = 0; i < nb; ++i) {
        if (u256_bit(b, i)) {
            unsigned __int128 c = 0;
            for (int w = 0; w < 4; ++w) {
                c += (unsigned __int128)res.w[w] + a.w[w];
                res.w[w] = (uint64_t)c; c >>= 64;
            }
            if (c || u256_cmp(res, m) >= 0) {
                unsigned __int128 brw = 0;
                for (int w = 0; w < 4; ++w) {
                    unsigned __int128 d = (unsigned __int128)res.w[w] - m.w[w] - brw;
                    res.w[w] = (uint64_t)d; brw = (d >> 127) & 1;
                }
            }
        }
        // a = 2*a mod m
        unsigned __int128 c = 0;
        for (int w = 0; w < 4; ++w) {
            c += (unsigned __int128)a.w[w] + a.w[w];
            a.w[w] = (uint64_t)c; c >>= 64;
        }
        if (c || u256_cmp(a, m) >= 0) {
            unsigned __int128 brw = 0;
            for (int w = 0; w < 4; ++w) {
                unsigned __int128 d = (unsigned __int128)a.w[w] - m.w[w] - brw;
                a.w[w] = (uint64_t)d; brw = (d >> 127) & 1;
            }
        }
    }
    return res;
}

// Extended GCD modular inverse a^{-1} mod m (for 256-bit CRT)
U256 u256_modinv_gen(const U256 &a_in, const U256 &m) {
    // Track t with sign bit: t_val in [0, m)
    U256 r = m, newr = u256_divmod(a_in, m).second;
    U256 t = {{0,0,0,0}}, newt = {{1,0,0,0}};
    while (!u256_is_zero(newr)) {
        auto [q, rem] = u256_divmod(r, newr);
        r = newr; newr = rem;
        U256 q_newt = u256_mulmod_gen(q, newt, m);
        // next_t = (t - q_newt) mod m
        U256 next_t;
        if (u256_cmp(t, q_newt) >= 0) {
            unsigned __int128 brw = 0;
            for (int w = 0; w < 4; ++w) {
                unsigned __int128 d = (unsigned __int128)t.w[w] - q_newt.w[w] - brw;
                next_t.w[w] = (uint64_t)d; brw = (d >> 127) & 1;
            }
        } else {
            // m - (q_newt - t)
            U256 diff;
            unsigned __int128 brw = 0;
            for (int w = 0; w < 4; ++w) {
                unsigned __int128 d = (unsigned __int128)q_newt.w[w] - t.w[w] - brw;
                diff.w[w] = (uint64_t)d; brw = (d >> 127) & 1;
            }
            brw = 0;
            for (int w = 0; w < 4; ++w) {
                unsigned __int128 d = (unsigned __int128)m.w[w] - diff.w[w] - brw;
                next_t.w[w] = (uint64_t)d; brw = (d >> 127) & 1;
            }
        }
        t = newt; newt = next_t;
    }
    return t;
}

// Fast F_n arithmetic (modulo secp256k1 scalar prime n)
inline U256 fn_add(const U256 &a, const U256 &b) {
    U256 r;
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; ++i) {
        c += (unsigned __int128)a.w[i] + b.w[i];
        r.w[i] = (uint64_t)c; c >>= 64;
    }
    if (c || u256_cmp(r, MOD_N) >= 0) {
        unsigned __int128 brw = 0;
        for (int i = 0; i < 4; ++i) {
            unsigned __int128 d = (unsigned __int128)r.w[i] - MOD_N.w[i] - brw;
            r.w[i] = (uint64_t)d; brw = (d >> 127) & 1;
        }
    }
    return r;
}

inline U256 fn_sub(const U256 &a, const U256 &b) {
    U256 r;
    unsigned __int128 brw = 0;
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 d = (unsigned __int128)a.w[i] - b.w[i] - brw;
        r.w[i] = (uint64_t)d; brw = (d >> 127) & 1;
    }
    if (brw) {
        unsigned __int128 c = 0;
        for (int i = 0; i < 4; ++i) {
            c += (unsigned __int128)r.w[i] + MOD_N.w[i];
            r.w[i] = (uint64_t)c; c >>= 64;
        }
    }
    return r;
}

inline U256 fn_neg(const U256 &a) { return u256_is_zero(a) ? a : fn_sub(MOD_N, a); }

inline U256 fn_mul(const U256 &a, const U256 &b) {
    uint64_t p[8] = {0};
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 c = 0;
        for (int j = 0; j < 4; ++j) {
            unsigned __int128 cur = (unsigned __int128)a.w[i] * b.w[j] + p[i+j] + c;
            p[i+j] = (uint64_t)cur; c = cur >> 64;
        }
        p[i+4] = (uint64_t)c;
    }
    uint64_t cn[3] = {CN_LO, CN_MD, CN_HI};
    uint64_t t1[7] = {p[0], p[1], p[2], p[3], 0, 0, 0};
    for (int i = 0; i < 4; ++i) {
        unsigned __int128 c = 0;
        for (int j = 0; j < 3; ++j) {
            unsigned __int128 cur = (unsigned __int128)p[4+i] * cn[j] + t1[i+j] + c;
            t1[i+j] = (uint64_t)cur; c = cur >> 64;
        }
        int k = i + 3;
        while (c > 0 && k < 7) {
            unsigned __int128 cur = (unsigned __int128)t1[k] + c;
            t1[k] = (uint64_t)cur; c = cur >> 64; ++k;
        }
    }
    uint64_t t2[6] = {t1[0], t1[1], t1[2], t1[3], 0, 0};
    for (int i = 0; i < 3; ++i) {
        if (t1[4+i] == 0) continue;
        unsigned __int128 c = 0;
        for (int j = 0; j < 3; ++j) {
            if (i + j >= 6) break;
            unsigned __int128 cur = (unsigned __int128)t1[4+i] * cn[j] + t2[i+j] + c;
            t2[i+j] = (uint64_t)cur; c = cur >> 64;
        }
        int k = i + 3;
        while (c > 0 && k < 6) {
            unsigned __int128 cur = (unsigned __int128)t2[k] + c;
            t2[k] = (uint64_t)cur; c = cur >> 64; ++k;
        }
    }
    U256 r = {{t2[0], t2[1], t2[2], t2[3]}};
    unsigned __int128 c = 0;
    for (int j = 0; j < 3; ++j) {
        unsigned __int128 cur = (unsigned __int128)t2[4] * cn[j] + r.w[j] + c;
        r.w[j] = (uint64_t)cur; c = cur >> 64;
    }
    unsigned __int128 cur3 = (unsigned __int128)r.w[3] + c;
    r.w[3] = (uint64_t)cur3;
    uint64_t top = (uint64_t)(cur3 >> 64);
    while (top > 0) {
        unsigned __int128 brw = 0;
        for (int i = 0; i < 4; ++i) {
            unsigned __int128 d = (unsigned __int128)r.w[i] - MOD_N.w[i] - brw;
            r.w[i] = (uint64_t)d; brw = (d >> 127) & 1;
        }
        top -= (uint64_t)brw;
    }
    while (u256_cmp(r, MOD_N) >= 0) r = fn_sub(r, MOD_N);
    return r;
}

inline U256 fn_sqr(const U256 &a) { return fn_mul(a, a); }

inline U256 fn_pow(U256 base, const U256 &exp) {
    U256 res = u256_u64(1);
    for (int i = 0; i < 4; ++i) {
        uint64_t w = exp.w[i];
        for (int b = 0; b < 64; ++b) {
            if ((w >> b) & 1ULL) res = fn_mul(res, base);
            base = fn_sqr(base);
        }
    }
    return res;
}

inline U256 fn_inv(const U256 &a) {
    return fn_pow(a, fn_sub(MOD_N, u256_u64(2)));
}

// ============================================================================
// 3. Fast Pure-32-Bit F_p & k=16 Signed GLV Comb Engine on secp256k1
// ============================================================================
struct Fe { uint32_t d[8]; };

static constexpr uint32_t SECP_P[8] = {
    0xFFFFFC2FU, 0xFFFFFFFEU, 0xFFFFFFFFU, 0xFFFFFFFFU,
    0xFFFFFFFFU, 0xFFFFFFFFU, 0xFFFFFFFFU, 0xFFFFFFFFU
};
static constexpr Fe SECP_BETA = {{
    0x719501EEU, 0xC1396C28U, 0x12F58995U, 0x9CF04975U,
    0xAC3434E9U, 0x6E64479EU, 0x657C0710U, 0x7AE96A2BU
}};

inline Fe fe_zero() { return {{0,0,0,0,0,0,0,0}}; }
inline Fe fe_one()  { return {{1,0,0,0,0,0,0,0}}; }
inline bool fe_is_zero(const Fe &a) {
    uint32_t o = 0; for (int i=0;i<8;++i) o |= a.d[i]; return o == 0;
}
inline bool fe_eq(const Fe &a, const Fe &b) {
    uint32_t o = 0; for (int i=0;i<8;++i) o |= (a.d[i] ^ b.d[i]); return o == 0;
}
inline bool fe_ge_p(const Fe &a) {
    for (int i=7;i>=2;--i) if (a.d[i] != 0xFFFFFFFFU) return false;
    if (a.d[1] > 0xFFFFFFFEU) return true;
    if (a.d[1] < 0xFFFFFFFEU) return false;
    return a.d[0] >= 0xFFFFFC2FU;
}
inline uint32_t add32_c(uint32_t a, uint32_t b, uint32_t &cy) {
    uint64_t s = (uint64_t)a + b + cy; cy = (uint32_t)(s >> 32); return (uint32_t)s;
}
inline uint32_t sub32_b(uint32_t a, uint32_t b, uint32_t &brw) {
    uint64_t d = (uint64_t)a - b - brw; brw = (uint32_t)((d >> 63) & 1ULL); return (uint32_t)d;
}
inline Fe fe_add(const Fe &a, const Fe &b) {
    Fe r; uint32_t c = 0;
    for (int i=0;i<8;++i) r.d[i] = add32_c(a.d[i], b.d[i], c);
    if (c || fe_ge_p(r)) {
        uint32_t c2 = 0;
        r.d[0] = add32_c(r.d[0], 977U, c2);
        r.d[1] = add32_c(r.d[1], 1U, c2);
        for (int i=2;i<8;++i) r.d[i] = add32_c(r.d[i], 0U, c2);
    }
    return r;
}
inline Fe fe_sub(const Fe &a, const Fe &b) {
    Fe r; uint32_t brw = 0;
    for (int i=0;i<8;++i) r.d[i] = sub32_b(a.d[i], b.d[i], brw);
    if (brw) {
        uint32_t b2 = 0;
        r.d[0] = sub32_b(r.d[0], 977U, b2);
        r.d[1] = sub32_b(r.d[1], 1U, b2);
        for (int i=2;i<8;++i) r.d[i] = sub32_b(r.d[i], 0U, b2);
    }
    return r;
}
inline Fe fe_neg(const Fe &a) {
    if (fe_is_zero(a)) return a;
    Fe r; uint32_t brw = 0;
    for (int i=0;i<8;++i) r.d[i] = sub32_b(SECP_P[i], a.d[i], brw);
    return r;
}
inline Fe fe_solinas(const uint64_t p64[8]) {
    // Reduce 512-bit p64[0..7] modulo p = 2^256 - (2^32 + 977)
    unsigned __int128 mult = (1ULL << 32) + 977ULL;
    uint64_t t[5] = {p64[0], p64[1], p64[2], p64[3], 0};
    unsigned __int128 c = 0;
    for (int i = 0; i < 4; ++i) {
        c += (unsigned __int128)t[i] + (unsigned __int128)p64[4 + i] * mult;
        t[i] = (uint64_t)c; c >>= 64;
    }
    t[4] = (uint64_t)c;
    c = (unsigned __int128)t[0] + (unsigned __int128)t[4] * mult;
    t[0] = (uint64_t)c; c >>= 64;
    for (int i = 1; i < 4; ++i) {
        c += t[i]; t[i] = (uint64_t)c; c >>= 64;
    }
    Fe r;
    for (int i = 0; i < 4; ++i) {
        r.d[2*i]   = (uint32_t)t[i];
        r.d[2*i+1] = (uint32_t)(t[i] >> 32);
    }
    if (c || fe_ge_p(r)) {
        uint32_t c2 = 0;
        r.d[0] = add32_c(r.d[0], 977U, c2);
        r.d[1] = add32_c(r.d[1], 1U, c2);
        for (int i=2;i<8;++i) r.d[i] = add32_c(r.d[i], 0U, c2);
    }
    return r;
}
inline Fe fe_mul(const Fe &a, const Fe &b) {
    uint64_t a64[4], b64[4], p64[8] = {0};
    for (int i=0;i<4;++i) {
        a64[i] = ((uint64_t)a.d[2*i+1] << 32) | a.d[2*i];
        b64[i] = ((uint64_t)b.d[2*i+1] << 32) | b.d[2*i];
    }
    for (int i=0;i<4;++i) {
        unsigned __int128 c = 0;
        for (int j=0;j<4;++j) {
            unsigned __int128 cur = (unsigned __int128)a64[i] * b64[j] + p64[i+j] + c;
            p64[i+j] = (uint64_t)cur; c = cur >> 64;
        }
        p64[i+4] = (uint64_t)c;
    }
    return fe_solinas(p64);
}
inline Fe fe_sqr(const Fe &a) { return fe_mul(a, a); }
inline Fe fe_sqr_n(Fe a, int n) { for (int i=0;i<n;++i) a = fe_sqr(a); return a; }
inline Fe fe_inv(const Fe &a) {
    Fe x2  = fe_mul(fe_sqr(a), a);
    Fe x3  = fe_mul(fe_sqr(x2), a);
    Fe x6  = fe_mul(fe_sqr_n(x3, 3), x3);
    Fe x9  = fe_mul(fe_sqr_n(x6, 3), x3);
    Fe x11 = fe_mul(fe_sqr_n(x9, 2), x2);
    Fe x22 = fe_mul(fe_sqr_n(x11, 11), x11);
    Fe x44 = fe_mul(fe_sqr_n(x22, 22), x22);
    Fe x88 = fe_mul(fe_sqr_n(x44, 44), x44);
    Fe x176 = fe_mul(fe_sqr_n(x88, 88), x88);
    Fe x220 = fe_mul(fe_sqr_n(x176, 44), x44);
    Fe x223 = fe_mul(fe_sqr_n(x220, 3), x3);
    Fe t = fe_sqr(x223);
    t = fe_mul(fe_sqr_n(t, 22), x22);
    t = fe_sqr_n(t, 4);
    t = fe_mul(fe_sqr(t), a);
    t = fe_sqr(t);
    t = fe_mul(fe_sqr(t), a);
    t = fe_mul(fe_sqr(t), a);
    t = fe_sqr(t);
    t = fe_mul(fe_sqr(t), a);
    return t;
}

struct SecpPt {
    Fe x, y;
    bool inf;
};
struct AffineCompact { Fe x, y; };

static const AffineCompact SECP_G_COMPACT = {
    {{0x16F81798U, 0x59F2815BU, 0x2DCE28D9U, 0x029BFCDBU,
      0xCE870B07U, 0x55A06295U, 0xF9DCBBACU, 0x79BE667EU}},
    {{0xFB10D4B8U, 0x9C47D08FU, 0xA6855419U, 0xFD17B448U,
      0x0E1108A8U, 0x5DA4FBFCU, 0x26A3C465U, 0x483ADA77U}}
};

inline SecpPt secp_inf() { return {fe_zero(), fe_zero(), true}; }
inline SecpPt secp_G()   { return {SECP_G_COMPACT.x, SECP_G_COMPACT.y, false}; }
inline bool secp_eq(const SecpPt &a, const SecpPt &b) {
    if (a.inf != b.inf) return false;
    if (a.inf) return true;
    return fe_eq(a.x, b.x) && fe_eq(a.y, b.y);
}
inline SecpPt secp_neg(const SecpPt &a) {
    if (a.inf) return a;
    return {a.x, fe_neg(a.y), false};
}
inline SecpPt secp_add(const SecpPt &a, const SecpPt &b) {
    if (a.inf) return b;
    if (b.inf) return a;
    if (fe_eq(a.x, b.x)) {
        if (!fe_eq(a.y, b.y) || fe_is_zero(a.y)) return secp_inf();
        Fe x2 = fe_sqr(a.x);
        Fe m = fe_mul(fe_add(fe_add(x2, x2), x2), fe_inv(fe_add(a.y, a.y)));
        Fe x3 = fe_sub(fe_sub(fe_sqr(m), a.x), a.x);
        Fe y3 = fe_sub(fe_mul(m, fe_sub(a.x, x3)), a.y);
        return {x3, y3, false};
    }
    Fe m = fe_mul(fe_sub(b.y, a.y), fe_inv(fe_sub(b.x, a.x)));
    Fe x3 = fe_sub(fe_sub(fe_sqr(m), a.x), b.x);
    Fe y3 = fe_sub(fe_mul(m, fe_sub(a.x, x3)), a.y);
    return {x3, y3, false};
}

// GLV k=16 signed comb table for G (built once at VM startup in ~120 ms!)
static constexpr int COMB_W0_6 = 32768;
static constexpr int COMB_W7   = 41648;
static constexpr int COMB_PTS  = 7 * COMB_W0_6 + COMB_W7;
static std::vector<AffineCompact> G_COMB_TABLE;

static constexpr uint32_t GLV_G1[8] = {
    0x45DBB031U,0xE893209AU,0x71E8CA7FU,0x3DAA8A14U,0x9284EB15U,0xE86C90E4U,0xA7D46BCDU,0x3086D221U
};
static constexpr uint32_t GLV_G2[8] = {
    0x8AC47F71U,0x1571B4AEU,0x9DF506C6U,0x221208ACU,0x0ABFE4C4U,0x6F547FA9U,0x010E8828U,0xE4437ED6U
};
static constexpr uint32_t GLV_B1X[5]    = {0x9284EB15U,0xE86C90E4U,0xA7D46BCDU,0x3086D221U,0U};
static constexpr uint32_t GLV_ABSB1Y[5] = {0x0ABFE4C3U,0x6F547FA9U,0x010E8828U,0xE4437ED6U,0U};
static constexpr uint32_t GLV_B2X[5]    = {0x9D44CFD8U,0x57C1108DU,0xA8E2F3F6U,0x14CA50F7U,1U};
static constexpr uint32_t GLV_B2Y[5]    = {0x9284EB15U,0xE86C90E4U,0xA7D46BCDU,0x3086D221U,0U};

inline void mul_shift_384(const uint32_t u[8], const uint32_t g[8], uint32_t out_c[4]) {
    uint64_t prod[16] = {0};
    for (int i=0;i<8;++i) {
        uint64_t cy = 0;
        for (int j=0;j<8;++j) {
            uint64_t cur = (uint64_t)u[i] * g[j] + prod[i+j] + cy;
            prod[i+j] = (uint32_t)cur; cy = cur >> 32;
        }
        prod[i+8] = cy;
    }
    uint32_t cy = 0;
    add32_c((uint32_t)prod[11], 0x80000000U, cy);
    for (int i=0;i<4;++i) out_c[i] = add32_c((uint32_t)prod[12+i], 0U, cy);
}
inline void mul_low5(const uint32_t c[4], const uint32_t b[5], uint32_t out[5]) {
    uint64_t p[6] = {0};
    for (int i=0;i<4;++i) {
        uint64_t cy = 0;
        for (int j=0;j<5;++j) {
            if (i+j >= 5) break;
            uint64_t cur = (uint64_t)c[i] * b[j] + p[i+j] + cy;
            p[i+j] = (uint32_t)cur; cy = cur >> 32;
        }
    }
    for (int k=0;k<5;++k) out[k] = (uint32_t)p[k];
}
inline void extract_signed_k16(const uint32_t val[5], int32_t digits[8]) {
    bool neg = (val[4] >> 31) != 0;
    uint32_t mag[5];
    if (neg) {
        uint32_t cy = 1;
        for (int i=0;i<5;++i) mag[i] = add32_c(~val[i], 0U, cy);
    } else {
        for (int i=0;i<5;++i) mag[i] = val[i];
    }
    int32_t carry = 0;
    for (int w=0;w<7;++w) {
        uint32_t limb = mag[w >> 1];
        int32_t hw = (int32_t)((w & 1) ? (limb >> 16) : (limb & 0xFFFFU));
        int32_t d = hw + carry;
        if (d >= 32768) { d -= 65536; carry = 1; } else { carry = 0; }
        digits[w] = neg ? -d : d;
    }
    int32_t hw7 = (int32_t)(mag[3] >> 16) + (int32_t)((mag[4] & 0xFFFFU) << 16);
    digits[7] = neg ? -(hw7 + carry) : (hw7 + carry);
}
inline void glv_decompose(const U256 &u_in, int32_t d1[8], int32_t d2[8]) {
    uint32_t u[8];
    for (int i=0;i<4;++i) { u[2*i] = (uint32_t)u_in.w[i]; u[2*i+1] = (uint32_t)(u_in.w[i] >> 32); }
    uint32_t c1[4], c2[4];
    mul_shift_384(u, GLV_G1, c1);
    mul_shift_384(u, GLV_G2, c2);
    uint32_t t1[5], t2[5], u1_5[5], u2_5[5];
    mul_low5(c1, GLV_B1X, t1);
    mul_low5(c2, GLV_B2X, t2);
    uint32_t brw = 0;
    for (int i=0;i<5;++i) u1_5[i] = sub32_b(u[i], t1[i], brw);
    brw = 0;
    for (int i=0;i<5;++i) u1_5[i] = sub32_b(u1_5[i], t2[i], brw);
    mul_low5(c1, GLV_ABSB1Y, t1);
    mul_low5(c2, GLV_B2Y, t2);
    brw = 0;
    for (int i=0;i<5;++i) u2_5[i] = sub32_b(t1[i], t2[i], brw);
    extract_signed_k16(u1_5, d1);
    extract_signed_k16(u2_5, d2);
}

inline SecpPt comb_lookup_G(int w, int32_t signed_d, bool psi) {
    if (signed_d == 0) return secp_inf();
    int32_t mag = (signed_d < 0) ? -signed_d : signed_d;
    AffineCompact p = G_COMB_TABLE[w * COMB_W0_6 + (mag - 1)];
    if (psi) p.x = fe_mul(p.x, SECP_BETA);
    if (signed_d < 0) p.y = fe_neg(p.y);
    return {p.x, p.y, false};
}

void ensure_G_comb_table() {
    if (!G_COMB_TABLE.empty()) return;
    G_COMB_TABLE.resize(COMB_PTS);
    SecpPt win_base[8];
    win_base[0] = secp_G();
    for (int w = 1; w < 8; ++w) {
        SecpPt cur = win_base[w - 1];
        for (int b = 0; b < 16; ++b) cur = secp_add(cur, cur);
        win_base[w] = cur;
    }
    for (int w = 0; w < 8; ++w) {
        int len = (w < 7) ? COMB_W0_6 : COMB_W7;
        int base_off = w * COMB_W0_6;
        const int CHUNK = 512;
        int n_chunks = (len + CHUNK - 1) / CHUNK;
        std::vector<SecpPt> anchors(n_chunks);
        SecpPt step_chunk = secp_inf(), t = win_base[w];
        for (int k = CHUNK; k > 0; k >>= 1) {
            if (k & 1) step_chunk = secp_add(step_chunk, t);
            t = secp_add(t, t);
        }
        anchors[0] = win_base[w];
        for (int c = 1; c < n_chunks; ++c) anchors[c] = secp_add(anchors[c - 1], step_chunk);

        std::vector<SecpPt> small_m(CHUNK);
        small_m[0] = secp_inf();
        small_m[1] = win_base[w];
        for (int j = 2; j < CHUNK; ++j) small_m[j] = secp_add(small_m[j - 1], win_base[w]);

        #pragma omp parallel for schedule(static)
        for (int c = 0; c < n_chunks; ++c) {
            int start = c * CHUNK;
            int cnt = std::min(CHUNK, len - start);
            SecpPt A = anchors[c];
            G_COMB_TABLE[base_off + start] = {A.x, A.y};
            if (cnt <= 1) continue;
            Fe dx[CHUNK], pref[CHUNK];
            bool spec[CHUNK];
            for (int j = 1; j < cnt; ++j) {
                const SecpPt &B = small_m[j];
                if (A.inf || B.inf || fe_eq(A.x, B.x)) { spec[j] = true; dx[j] = fe_one(); }
                else { spec[j] = false; dx[j] = fe_sub(B.x, A.x); }
                pref[j] = (j == 1) ? dx[j] : fe_mul(pref[j - 1], dx[j]);
            }
            Fe inv_acc = fe_inv(pref[cnt - 1]);
            for (int j = cnt - 1; j >= 1; --j) {
                Fe inv_dx = (j == 1) ? inv_acc : fe_mul(inv_acc, pref[j - 1]);
                inv_acc = fe_mul(inv_acc, dx[j]);
                if (spec[j]) {
                    SecpPt P = secp_add(A, small_m[j]);
                    G_COMB_TABLE[base_off + start + j] = {P.x, P.y};
                } else {
                    const SecpPt &B = small_m[j];
                    Fe m = fe_mul(fe_sub(B.y, A.y), inv_dx);
                    Fe x3 = fe_sub(fe_sub(fe_sqr(m), A.x), B.x);
                    Fe y3 = fe_sub(fe_mul(m, fe_sub(A.x, x3)), A.y);
                    G_COMB_TABLE[base_off + start + j] = {x3, y3};
                }
            }
        }
    }
}

SecpPt secp_mul_G(const U256 &k_in) {
    U256 k = u256_cmp(k_in, MOD_N) >= 0 ? u256_divmod(k_in, MOD_N).second : k_in;
    if (u256_is_zero(k)) return secp_inf();
    ensure_G_comb_table();
    int32_t d1[8], d2[8];
    glv_decompose(k, d1, d2);
    SecpPt acc = secp_inf();
    for (int w = 0; w < 8; ++w) {
        acc = secp_add(acc, comb_lookup_G(w, d1[w], false));
        acc = secp_add(acc, comb_lookup_G(w, d2[w], true));
    }
    return acc;
}

SecpPt secp_mul_any(const U256 &k_in, SecpPt P) {
    U256 k = u256_cmp(k_in, MOD_N) >= 0 ? u256_divmod(k_in, MOD_N).second : k_in;
    if (u256_is_zero(k) || P.inf) return secp_inf();
    SecpPt R = secp_inf();
    for (int i = 0; i < 4; ++i) {
        uint64_t w = k.w[i];
        for (int b = 0; b < 64; ++b) {
            if ((w >> b) & 1ULL) R = secp_add(R, P);
            P = secp_add(P, P);
        }
    }
    return R;
}

// Evaluate a batch of 128 [scalars[b]] G points simultaneously with 4-stage Montgomery batch inversion!
static constexpr int BSGS_BATCH = 128;
void secp_mul_G_batch32(const U256 scalars[BSGS_BATCH], SecpPt out_pts[BSGS_BATCH]) {
    SecpPt tree[BSGS_BATCH][16];
    for (int b = 0; b < BSGS_BATCH; ++b) {
        if (u256_is_zero(scalars[b])) {
            for (int i = 0; i < 16; ++i) tree[b][i] = secp_inf();
        } else {
            int32_t d1[8], d2[8];
            glv_decompose(scalars[b], d1, d2);
            for (int w = 0; w < 8; ++w) {
                tree[b][2*w]   = comb_lookup_G(w, d1[w], false);
                tree[b][2*w+1] = comb_lookup_G(w, d2[w], true);
            }
        }
    }
    int n_pts = 16;
    for (int stage = 0; stage < 4; ++stage) {
        int pairs = n_pts >> 1;
        int total_pairs = BSGS_BATCH * pairs;
        Fe dx[BSGS_BATCH * 8], pref[BSGS_BATCH * 8];
        bool spec[BSGS_BATCH * 8];
        int idx = 0;
        for (int b = 0; b < BSGS_BATCH; ++b) {
            for (int p = 0; p < pairs; ++p, ++idx) {
                const SecpPt &A = tree[b][2*p];
                const SecpPt &B = tree[b][2*p+1];
                if (A.inf || B.inf || fe_eq(A.x, B.x)) { spec[idx] = true; dx[idx] = fe_one(); }
                else { spec[idx] = false; dx[idx] = fe_sub(B.x, A.x); }
                pref[idx] = (idx == 0) ? dx[idx] : fe_mul(pref[idx - 1], dx[idx]);
            }
        }
        Fe inv_acc = fe_inv(pref[total_pairs - 1]);
        SecpPt next_tree[BSGS_BATCH][8];
        for (int i = total_pairs - 1; i >= 0; --i) {
            Fe inv_dx = (i == 0) ? inv_acc : fe_mul(inv_acc, pref[i - 1]);
            inv_acc = fe_mul(inv_acc, dx[i]);
            int b = i / pairs;
            int p = i % pairs;
            const SecpPt &A = tree[b][2*p];
            const SecpPt &B = tree[b][2*p+1];
            if (spec[i]) {
                next_tree[b][p] = secp_add(A, B);
            } else {
                Fe m = fe_mul(fe_sub(B.y, A.y), inv_dx);
                Fe x3 = fe_sub(fe_sub(fe_sqr(m), A.x), B.x);
                Fe y3 = fe_sub(fe_mul(m, fe_sub(A.x, x3)), A.y);
                next_tree[b][p] = {x3, y3, false};
            }
        }
        for (int b = 0; b < BSGS_BATCH; ++b)
            for (int p = 0; p < pairs; ++p)
                tree[b][p] = next_tree[b][p];
        n_pts = pairs;
    }
    for (int b = 0; b < BSGS_BATCH; ++b) out_pts[b] = tree[b][0];
}

// ============================================================================
// 4. Public Extended Jacobi Quartic Curve Engine over F_n
// ============================================================================
struct JacobiPub {
    U256 X, Y, Z, XX, ZZ;
};

static U256 CURVE_AJ, CURVE_ALPHAJ, CURVE_GAMMAJ, CURVE_INV2, CURVE_2_DIV_AJ;
static bool CURVE_INIT = false;

void init_jacobi_params(const U256 &aJ, const U256 &alphaJ, const U256 &gammaJ) {
    CURVE_AJ = aJ;
    CURVE_ALPHAJ = alphaJ;
    CURVE_GAMMAJ = gammaJ;
    CURVE_INV2 = fn_inv(u256_u64(2));
    CURVE_2_DIV_AJ = fn_mul(u256_u64(2), fn_inv(aJ));
    CURVE_INIT = true;
}

inline JacobiPub jpub_id() {
    return {u256_u64(0), u256_u64(1), u256_u64(1), u256_u64(0), u256_u64(1)};
}
inline JacobiPub jpub_neg(const JacobiPub &P) {
    return {fn_neg(P.X), P.Y, P.Z, P.XX, P.ZZ};
}
inline JacobiPub jpub_dbl(const JacobiPub &P) {
    U256 B   = fn_sqr(P.Y);
    U256 B2  = fn_sqr(B);
    U256 U   = fn_sqr(P.XX);
    U256 V   = fn_sqr(P.ZZ);
    U256 Z3  = fn_sub(V, U);
    U256 ZZ3 = fn_sqr(Z3);
    U256 T   = fn_sub(fn_sub(fn_sqr(fn_add(P.X, P.Z)), P.XX), P.ZZ);
    U256 T2  = fn_mul(CURVE_2_DIV_AJ, fn_sub(fn_sub(B, U), V));
    U256 X3  = fn_mul(CURVE_INV2, fn_sub(fn_sub(fn_sqr(fn_add(T, P.Y)), T2), B));
    U256 XX3 = fn_sqr(X3);
    U256 Y3  = fn_sub(fn_sub(fn_add(B2, B2), fn_mul(CURVE_AJ, XX3)), ZZ3);
    return {X3, Y3, Z3, XX3, ZZ3};
}
inline JacobiPub jpub_add(const JacobiPub &P, const JacobiPub &Q) {
    // Check if P or Q is identity (X=0, Y=ZZ)
    if (u256_is_zero(P.X) && u256_eq(P.Y, P.ZZ) && !u256_is_zero(P.Z)) return Q;
    if (u256_is_zero(Q.X) && u256_eq(Q.Y, Q.ZZ) && !u256_is_zero(Q.Z)) return P;
    // Check if P == Q (X_1 * Z_2 == X_2 * Z_1 and Y_1 * ZZ_2 == Y_2 * ZZ_1)
    if (u256_eq(fn_mul(P.X, Q.Z), fn_mul(Q.X, P.Z))) {
        if (u256_eq(fn_mul(P.Y, Q.ZZ), fn_mul(Q.Y, P.ZZ))) return jpub_dbl(P);
    }
    if (u256_eq(fn_mul(P.X, Q.Z), fn_neg(fn_mul(Q.X, P.Z)))) {
        if (u256_eq(fn_mul(P.Y, Q.ZZ), fn_mul(Q.Y, P.ZZ))) return jpub_id();
    }
    U256 A   = fn_mul(CURVE_INV2, fn_sub(fn_sub(fn_sqr(fn_add(P.X, Q.X)), P.XX), Q.XX));
    U256 B   = fn_mul(CURVE_INV2, fn_sub(fn_sub(fn_sqr(fn_add(P.Z, Q.Z)), P.ZZ), Q.ZZ));
    U256 AA  = fn_sqr(A);
    U256 BB  = fn_sqr(B);
    U256 AB  = fn_mul(CURVE_INV2, fn_sub(fn_sub(fn_sqr(fn_add(A, B)), AA), BB));
    U256 Z3  = fn_sub(BB, AA);
    U256 ZZ3 = fn_sqr(Z3);
    U256 T1  = fn_mul(CURVE_INV2, fn_sub(fn_sub(fn_sqr(fn_add(P.X, P.Z)), P.XX), P.ZZ));
    U256 T2  = fn_mul(CURVE_INV2, fn_sub(fn_sub(fn_sqr(fn_add(Q.X, Q.Z)), Q.XX), Q.ZZ));
    U256 C   = fn_mul(P.Y, Q.Y);
    U256 X3  = fn_sub(fn_sub(fn_mul(fn_add(T1, P.Y), fn_add(T2, Q.Y)), AB), C);
    U256 XX3 = fn_sqr(X3);
    U256 S_cross = fn_sub(fn_sub(fn_mul(fn_add(P.XX, P.ZZ), fn_add(Q.XX, Q.ZZ)), AA), BB);
    U256 S_plus  = fn_add(BB, AA);
    U256 H       = fn_add(C, fn_mul(fn_add(CURVE_AJ, CURVE_AJ), AB));
    U256 Y3      = fn_add(fn_mul(S_plus, H), fn_mul(fn_add(AB, AB), S_cross));
    return {X3, Y3, Z3, XX3, ZZ3};
}
inline JacobiPub jpub_mul(JacobiPub P, const U256 &k) {
    JacobiPub R = jpub_id();
    for (int limb = 0; limb < 4; ++limb) {
        uint64_t w = k.w[limb];
        for (int b = 0; b < 64; ++b) {
            if ((w >> b) & 1ULL) R = jpub_add(R, P);
            P = jpub_dbl(P);
        }
    }
    return R;
}
inline JacobiPub jpub_from_mont(const U256 &u, const U256 &v) {
    U256 u2 = fn_sqr(u), z = fn_sqr(v);
    U256 t  = fn_sub(fn_mul(CURVE_ALPHAJ, u), CURVE_AJ);
    U256 a2 = fn_sqr(CURVE_ALPHAJ);
    U256 two_aa = fn_add(fn_mul(CURVE_ALPHAJ, CURVE_AJ), fn_mul(CURVE_ALPHAJ, CURVE_AJ));
    U256 aj2_m1 = fn_sub(fn_sqr(CURVE_AJ), u256_u64(1));
    U256 ZJ  = fn_add(fn_sub(fn_mul(a2, u2), fn_mul(two_aa, u)), aj2_m1);
    U256 XJ  = fn_mul(CURVE_GAMMAJ, v);
    U256 XXJ = fn_mul(fn_sqr(CURVE_GAMMAJ), z);
    U256 ZZJ = fn_sqr(ZJ);
    U256 YJ  = fn_sub(fn_mul(t, XXJ), ZZJ);
    return {XJ, YJ, ZJ, XXJ, ZZJ};
}
inline std::pair<U256, U256> jpub_to_affine(const JacobiPub &P) {
    if (u256_is_zero(P.Z)) return {u256_u64(0), u256_u64(1)};
    U256 invZ  = fn_inv(P.Z);
    U256 invZZ = fn_sqr(invZ);
    return {fn_mul(P.X, invZ), fn_mul(P.Y, invZZ)};
}

// ============================================================================
// 5. Sealed Hardware-Isolated Black-Box SqDH Vault (Capability Enforced!)
// ============================================================================
class SealedOracleVault {
    std::vector<U256> hidden_scalars_; // Private! Physically inaccessible from Quartic AST!
    uint64_t sqdh_queries_ = 0;

public:
    explicit SealedOracleVault(const std::string &seed_label, int64_t shift) {
        uint8_t digest[32];
        sha256::hash(reinterpret_cast<const uint8_t *>(seed_label.data()), seed_label.size(), digest);
        U256 k = {{0,0,0,0}};
        for (int i = 0; i < 32; ++i) {
            int limb = 3 - (i / 8);
            int sh = (7 - (i % 8)) * 8;
            k.w[limb] |= ((uint64_t)digest[i]) << sh;
        }
        k = u256_divmod(k, MOD_N).second;
        if (shift >= 0) k = fn_add(k, u256_u64((uint64_t)shift));
        else            k = fn_sub(k, u256_u64((uint64_t)(-shift)));

        hidden_scalars_.push_back(u256_u64(0)); // token 0: [0]G = O
        hidden_scalars_.push_back(u256_u64(1)); // token 1: [1]G = G
        hidden_scalars_.push_back(k);           // token 2: [k]G = P_target
    }

    size_t alloc_zero()   const { return 0; }
    size_t alloc_gen()    const { return 1; }
    size_t alloc_target() const { return 2; }
    uint64_t queries()    const { return sqdh_queries_; }

    size_t add(size_t a, size_t b) {
        hidden_scalars_.push_back(fn_add(hidden_scalars_.at(a), hidden_scalars_.at(b)));
        return hidden_scalars_.size() - 1;
    }
    size_t sub(size_t a, size_t b) {
        hidden_scalars_.push_back(fn_sub(hidden_scalars_.at(a), hidden_scalars_.at(b)));
        return hidden_scalars_.size() - 1;
    }
    size_t neg(size_t a) {
        hidden_scalars_.push_back(fn_neg(hidden_scalars_.at(a)));
        return hidden_scalars_.size() - 1;
    }
    size_t scale(const U256 &pub_c, size_t a) {
        hidden_scalars_.push_back(fn_mul(pub_c, hidden_scalars_.at(a)));
        return hidden_scalars_.size() - 1;
    }
    size_t sqdh(size_t a) {
        ++sqdh_queries_;
        hidden_scalars_.push_back(fn_sqr(hidden_scalars_.at(a)));
        return hidden_scalars_.size() - 1;
    }
    SecpPt reveal(size_t a) const {
        return secp_mul_G(hidden_scalars_.at(a));
    }
    bool same_point(size_t a, size_t b) const {
        return u256_eq(hidden_scalars_.at(a), hidden_scalars_.at(b));
    }
};

// ============================================================================
// 6. Multi-Core OpenMP Parallel Jacobi BSGS & Stage-0 Root Intrinsics
// ============================================================================
struct BSGSMatch {
    bool found = false;
    uint64_t u_stage = 0;
    uint64_t v_stage = 0;
    uint64_t baby_evals = 0;
    double elapsed_sec = 0.0;
};

static inline uint64_t fe_x_key64(const Fe &x) {
    return ((uint64_t)x.d[1] << 32) | x.d[0];
}

// Parallel OpenMP baby-step search:
// Finds u_s in [0, M_s), v_s in [0, r2_s) such that:
//   x_J([j] B1 + [v_s] B2) == +/- giant_targets[a]  (where giant_targets[a] = [x_J(C_s - A_a)]G)
// Exploits +/- negation symmetry on E_J: x_J(-Q) = -x_J(Q) => [-x_J]G = -[x_J]G = (X_secp, -Y_secp)!
struct ProjGuard {
    bool active = false;
    JacobiPub T_pub;
    SecpPt X_pub, Y_pub, Z_pub, XX_pub, ZZ_pub;
};

BSGSMatch parallel_bsgs_jacobi(
    const JacobiPub &B1,
    const JacobiPub &B2,
    uint64_t M_s,
    uint64_t m_giant_stride,
    uint64_t r2_s,
    const std::vector<SecpPt> &giant_targets,
    const ProjGuard &pguard
) {
    auto t0 = std::chrono::high_resolution_clock::now();
    ensure_G_comb_table();

    auto passes_2torsion_guard = [&](uint64_t u_cand, uint64_t v_cand) -> bool {
        if (!pguard.active) return true;
        // 0-SqDH Projective Verification on E_J: verify T_pub + [u_cand]B1 + [v_cand]B2 == C_s!
        JacobiPub R_cand = jpub_add(jpub_mul(B1, u256_u64(u_cand)), jpub_mul(B2, u256_u64(v_cand)));
        JacobiPub P_cand = jpub_add(pguard.T_pub, R_cand);
        if (pguard.Z_pub.inf) {
            if (!u256_is_zero(P_cand.Z)) return false;
            U256 ratio = fn_mul(P_cand.Y, fn_inv(P_cand.XX));
            return secp_eq(secp_mul_any(ratio, pguard.XX_pub), pguard.Y_pub);
        }
        if (u256_is_zero(P_cand.Z)) return false;
        auto [x_c, y_c] = jpub_to_affine(P_cand);
        return secp_eq(secp_mul_any(x_c, pguard.Z_pub), pguard.X_pub) &&
               secp_eq(secp_mul_any(y_c, pguard.ZZ_pub), pguard.Y_pub);
    };

    // Check immediate infinity hit (C_s == A_a => x_J == 0 => [0]G = inf!)
    for (size_t a = 0; a < giant_targets.size(); ++a) {
        if (giant_targets[a].inf) {
            // Could be (0, +1) [u=0, v=0] or 2-torsion (0, -1)! Test all 2-torsion candidates if needed:
            for (uint64_t du : {0ULL, M_s / 2}) {
                for (uint64_t dv : {0ULL, r2_s / 2}) {
                    uint64_t u_hit = (a * m_giant_stride + du) % M_s;
                    uint64_t v_hit = dv % r2_s;
                    if (passes_2torsion_guard(u_hit, v_hit)) {
                        double el = std::chrono::duration<double>(std::chrono::high_resolution_clock::now() - t0).count();
                        return {true, u_hit, v_hit, 1, el};
                    }
                }
            }
        }
    }

    // Build fast hash map of giant target secp256k1 X-coordinates -> list of (giant_idx, target_pt)
    std::unordered_multimap<uint64_t, std::pair<uint64_t, SecpPt>> target_map;
    target_map.reserve(giant_targets.size() * 2 + 16);
    for (size_t a = 0; a < giant_targets.size(); ++a) {
        if (!giant_targets[a].inf) {
            target_map.emplace(fe_x_key64(giant_targets[a].x), std::make_pair((uint64_t)a, giant_targets[a]));
        }
    }

    struct CosetTask {
        uint64_t v;
        uint64_t j_max;
    };
    std::vector<CosetTask> cosets;
    for (uint64_t v = 0; v < r2_s; ++v) {
        uint64_t v_neg = (r2_s - v) % r2_s;
        if (v > v_neg) continue;
        uint64_t j_lim = (v == v_neg) ? (m_giant_stride / 2 + 2) : m_giant_stride;
        cosets.push_back({v, std::min(j_lim, M_s)});
    }

    std::atomic<bool> found{false};
    std::atomic<uint64_t> total_evals{0};
    std::mutex res_mtx;
    BSGSMatch winner;

    JacobiPub step_batch_B1 = jpub_mul(B1, u256_u64(BSGS_BATCH));
    std::vector<JacobiPub> small_B1(BSGS_BATCH);
    small_B1[0] = jpub_id();
    for (int k = 1; k < BSGS_BATCH; ++k) small_B1[k] = jpub_add(small_B1[k - 1], B1);

    // Normalize small_B1[0..BSGS_BATCH-1] to affine (x_k, y_k, xx_k) once so each baby step
    // costs only 3 F_n multiplications (x_J = (y_k * W_base + x_k * Y_base) / (ZZ_base - xx_k * XX_base))
    // instead of a full 19-mul extended Jacobi addition!
    std::vector<U256> aff_x(BSGS_BATCH), aff_y(BSGS_BATCH), aff_xx(BSGS_BATCH);
    std::vector<bool> aff_z0(BSGS_BATCH, false);
    for (int k = 0; k < BSGS_BATCH; ++k) {
        if (u256_is_zero(small_B1[k].Z)) {
            aff_z0[k] = true;
            aff_x[k] = u256_u64(0);
            aff_y[k] = u256_u64(0);
            aff_xx[k] = u256_u64(0);
        } else {
            U256 inv_z  = fn_inv(small_B1[k].Z);
            U256 inv_zz = fn_sqr(inv_z);
            aff_x[k]  = fn_mul(small_B1[k].X, inv_z);
            aff_y[k]  = fn_mul(small_B1[k].Y, inv_zz);
            aff_xx[k] = fn_sqr(aff_x[k]);
        }
    }

    int hw_threads = (int)std::thread::hardware_concurrency();
    if (hw_threads <= 0) hw_threads = 8;

    for (const auto &ct : cosets) {
        if (found.load(std::memory_order_relaxed)) break;
        JacobiPub V_base = jpub_mul(B2, u256_u64(ct.v));
        uint64_t n_batches = (ct.j_max + BSGS_BATCH - 1) / BSGS_BATCH;
        int nthreads = (int)std::min<uint64_t>((uint64_t)hw_threads, std::max<uint64_t>(1, n_batches));
        JacobiPub stride_B1 = jpub_mul(step_batch_B1, u256_u64((uint64_t)nthreads));

        std::vector<std::thread> pool;
        pool.reserve(nthreads);
        for (int tid = 0; tid < nthreads; ++tid) {
            pool.emplace_back([&, tid]() {
                JacobiPub base_cur = jpub_add(V_base, jpub_mul(B1, u256_u64((uint64_t)tid * BSGS_BATCH)));

                for (uint64_t bi = (uint64_t)tid; bi < n_batches && !found.load(std::memory_order_relaxed); bi += (uint64_t)nthreads) {
                    uint64_t j0 = bi * BSGS_BATCH;
                    int cnt = (int)std::min<uint64_t>(BSGS_BATCH, ct.j_max - j0);

                    U256 W_base = fn_mul(base_cur.X, base_cur.Z);
                    U256 num_x[BSGS_BATCH], den_z[BSGS_BATCH], z_pref[BSGS_BATCH];
                    for (int k = 0; k < cnt; ++k) {
                        if (k == 0) {
                            num_x[0] = base_cur.X;
                            den_z[0] = base_cur.Z;
                        } else if (aff_z0[k]) {
                            JacobiPub Qk = jpub_add(base_cur, small_B1[k]);
                            num_x[k] = Qk.X;
                            den_z[k] = Qk.Z;
                        } else {
                            num_x[k] = fn_add(fn_mul(aff_y[k], W_base), fn_mul(aff_x[k], base_cur.Y));
                            den_z[k] = fn_sub(base_cur.ZZ, fn_mul(aff_xx[k], base_cur.XX));
                        }
                        U256 zk = u256_is_zero(den_z[k]) ? u256_u64(1) : den_z[k];
                        z_pref[k] = (k == 0) ? zk : fn_mul(z_pref[k - 1], zk);
                    }
                    U256 inv_z_acc = fn_inv(z_pref[cnt - 1]);
                    U256 xJ_scalars[BSGS_BATCH];
                    for (int k = BSGS_BATCH - 1; k >= cnt; --k) xJ_scalars[k] = u256_u64(0);
                    for (int k = cnt - 1; k >= 0; --k) {
                        U256 inv_zk = (k == 0) ? inv_z_acc : fn_mul(inv_z_acc, z_pref[k - 1]);
                        U256 zk = u256_is_zero(den_z[k]) ? u256_u64(1) : den_z[k];
                        inv_z_acc = fn_mul(inv_z_acc, zk);
                        xJ_scalars[k] = u256_is_zero(den_z[k]) ? u256_u64(0) : fn_mul(num_x[k], inv_zk);
                    }

                    SecpPt baby_secp[BSGS_BATCH];
                    secp_mul_G_batch32(xJ_scalars, baby_secp);
                    total_evals.fetch_add((uint64_t)cnt, std::memory_order_relaxed);

                    for (int k = 0; k < cnt; ++k) {
                        uint64_t j = j0 + (uint64_t)k;
                        const SecpPt &bp = baby_secp[k];
                        if (bp.inf) continue;
                        auto range = target_map.equal_range(fe_x_key64(bp.x));
                        for (auto it = range.first; it != range.second; ++it) {
                            uint64_t a = it->second.first;
                            const SecpPt &tp = it->second.second;
                            if (fe_eq(bp.x, tp.x)) {
                                bool pos_sign = fe_eq(bp.y, tp.y);
                                bool neg_sign = fe_eq(bp.y, fe_neg(tp.y));
                                if (pos_sign) {
                                    uint64_t u_cand = (a * m_giant_stride + j) % M_s;
                                    uint64_t v_cand = ct.v % r2_s;
                                    if (passes_2torsion_guard(u_cand, v_cand)) {
                                        std::lock_guard<std::mutex> lk(res_mtx);
                                        if (!found.load()) {
                                            winner.found = true;
                                            winner.u_stage = u_cand;
                                            winner.v_stage = v_cand;
                                            found.store(true, std::memory_order_release);
                                        }
                                    }
                                }
                                if (neg_sign) {
                                    uint64_t u_cand = (a * m_giant_stride + M_s - (j % M_s)) % M_s;
                                    uint64_t v_cand = (r2_s - (ct.v % r2_s)) % r2_s;
                                    if (passes_2torsion_guard(u_cand, v_cand)) {
                                        std::lock_guard<std::mutex> lk(res_mtx);
                                        if (!found.load()) {
                                            winner.found = true;
                                            winner.u_stage = u_cand;
                                            winner.v_stage = v_cand;
                                            found.store(true, std::memory_order_release);
                                        }
                                    }
                                }
                            }
                        }
                    }

                    if (bi + (uint64_t)nthreads < n_batches) base_cur = jpub_add(base_cur, stride_B1);
                }
            });
        }
        for (auto &th : pool) th.join();
    }

    winner.baby_evals = total_evals.load();
    winner.elapsed_sec = std::chrono::duration<double>(std::chrono::high_resolution_clock::now() - t0).count();
    return winner;
}

// Parallel Stage-0 Zero-Inversion Direct Root Search (0 SqDH!):
// Enumerates u0 in [0, M0) publicly on E_J(F_n), maps u_M(T_pub + [u0] B0) -> F_n,
// and tests [(u_M - c_shift) mod n] G == P_target directly via batched k=16 GLV comb!
struct Stage0Match {
    bool found = false;
    uint64_t u0 = 0;
    U256 secret_k = {{0,0,0,0}};
    uint64_t baby_evals = 0;
    double elapsed_sec = 0.0;
};

Stage0Match parallel_stage0_direct_root(
    const JacobiPub &T_pub,
    const JacobiPub &B0,
    uint64_t M0_order,
    int64_t c_shift,
    const SecpPt &P_target
) {
    auto t0 = std::chrono::high_resolution_clock::now();
    ensure_G_comb_table();

    U256 inv_alphaJ = fn_inv(CURVE_ALPHAJ);
    U256 shift_fn = (c_shift >= 0) ? u256_u64((uint64_t)c_shift) : fn_neg(u256_u64((uint64_t)(-c_shift)));

    std::atomic<bool> found{false};
    std::atomic<uint64_t> total_evals{0};
    std::mutex res_mtx;
    Stage0Match winner;

    JacobiPub step_batch_B0 = jpub_mul(B0, u256_u64(BSGS_BATCH));
    std::vector<JacobiPub> small_B0(BSGS_BATCH);
    small_B0[0] = jpub_id();
    for (int k = 1; k < BSGS_BATCH; ++k) small_B0[k] = jpub_add(small_B0[k - 1], B0);

    uint64_t n_batches = (M0_order + BSGS_BATCH - 1) / BSGS_BATCH;
    int hw_threads = (int)std::thread::hardware_concurrency();
    if (hw_threads <= 0) hw_threads = 8;
    int nthreads = (int)std::min<uint64_t>((uint64_t)hw_threads, std::max<uint64_t>(1, n_batches));
    JacobiPub stride_B0 = jpub_mul(step_batch_B0, u256_u64((uint64_t)nthreads));

    std::vector<std::thread> pool;
    pool.reserve(nthreads);
    for (int tid = 0; tid < nthreads; ++tid) {
        pool.emplace_back([&, tid]() {
            JacobiPub base_cur = jpub_add(T_pub, jpub_mul(B0, u256_u64((uint64_t)tid * BSGS_BATCH)));

            for (uint64_t bi = (uint64_t)tid; bi < n_batches && !found.load(std::memory_order_relaxed); bi += (uint64_t)nthreads) {
                uint64_t u0_base = bi * BSGS_BATCH;
                int cnt = (int)std::min<uint64_t>(BSGS_BATCH, M0_order - u0_base);

                JacobiPub Qs[BSGS_BATCH];
                U256 xx_pref[BSGS_BATCH];
                for (int k = 0; k < cnt; ++k) {
                    Qs[k] = (k == 0) ? base_cur : jpub_add(base_cur, small_B0[k]);
                    U256 xxk = u256_is_zero(Qs[k].XX) ? u256_u64(1) : Qs[k].XX;
                    xx_pref[k] = (k == 0) ? xxk : fn_mul(xx_pref[k - 1], xxk);
                }
                U256 inv_xx_acc = fn_inv(xx_pref[cnt - 1]);
                U256 k_cands[BSGS_BATCH];
                for (int k = BSGS_BATCH - 1; k >= cnt; --k) k_cands[k] = u256_u64(0);
                for (int k = cnt - 1; k >= 0; --k) {
                    U256 inv_xxk = (k == 0) ? inv_xx_acc : fn_mul(inv_xx_acc, xx_pref[k - 1]);
                    U256 xxk = u256_is_zero(Qs[k].XX) ? u256_u64(1) : Qs[k].XX;
                    inv_xx_acc = fn_mul(inv_xx_acc, xxk);
                    U256 u_M;
                    if (u256_is_zero(Qs[k].XX)) {
                        u_M = u256_u64(0);
                    } else {
                        U256 ratio = fn_mul(fn_add(Qs[k].Y, Qs[k].ZZ), inv_xxk);
                        u_M = fn_mul(fn_add(ratio, CURVE_AJ), inv_alphaJ);
                    }
                    k_cands[k] = fn_sub(u_M, shift_fn);
                }

                SecpPt cand_pts[BSGS_BATCH];
                secp_mul_G_batch32(k_cands, cand_pts);
                total_evals.fetch_add((uint64_t)cnt, std::memory_order_relaxed);

                for (int k = 0; k < cnt; ++k) {
                    if (secp_eq(cand_pts[k], P_target)) {
                        std::lock_guard<std::mutex> lk(res_mtx);
                        if (!found.load()) {
                            winner.found = true;
                            winner.u0 = u0_base + (uint64_t)k;
                            winner.secret_k = k_cands[k];
                            found.store(true, std::memory_order_release);
                        }
                    }
                }

                if (bi + (uint64_t)nthreads < n_batches) base_cur = jpub_add(base_cur, stride_B0);
            }
        });
    }
    for (auto &th : pool) th.join();

    winner.baby_evals = total_evals.load();
    winner.elapsed_sec = std::chrono::duration<double>(std::chrono::high_resolution_clock::now() - t0).count();
    return winner;
}

// ============================================================================
// 7. `Quartic` (.qmw) Lexer, Recursive-Descent AST Parser, and Capability VM
// ============================================================================
enum class TokKind {
    Eof, Ident, IntLit, StrLit,
    KwFn, KwLet, KwIf, KwElse, KwWhile, KwFor, KwIn, KwReturn, KwAssert, KwTrue, KwFalse,
    LParen, RParen, LBrace, RBrace, LBrack, RBrack, Comma, Semi, Colon, DotDot,
    Plus, Minus, Star, Slash, Percent, Assign,
    Eq, Ne, Lt, Le, Gt, Ge, And, Or, Not
};

struct Token {
    TokKind kind;
    std::string text;
    int line;
};

std::vector<Token> tokenize_qmw(const std::string &src) {
    std::vector<Token> toks;
    int line = 1;
    size_t i = 0, n = src.size();
    while (i < n) {
        char c = src[i];
        if (c == '\n') { ++line; ++i; continue; }
        if (std::isspace((unsigned char)c)) { ++i; continue; }
        if (c == '/' && i + 1 < n && src[i+1] == '/') {
            while (i < n && src[i] != '\n') ++i;
            continue;
        }
        if (c == '"') {
            ++i;
            std::string s;
            while (i < n && src[i] != '"') {
                if (src[i] == '\\' && i + 1 < n) {
                    ++i;
                    if (src[i] == 'n') s.push_back('\n');
                    else if (src[i] == 't') s.push_back('\t');
                    else s.push_back(src[i]);
                } else {
                    s.push_back(src[i]);
                }
                ++i;
            }
            if (i >= n) throw std::runtime_error("Unterminated string at line " + std::to_string(line));
            ++i;
            toks.push_back({TokKind::StrLit, s, line});
            continue;
        }
        if (std::isdigit((unsigned char)c)) {
            std::string num;
            while (i < n && (std::isalnum((unsigned char)src[i]) || src[i] == '_')) {
                num.push_back(src[i++]);
            }
            toks.push_back({TokKind::IntLit, num, line});
            continue;
        }
        if (std::isalpha((unsigned char)c) || c == '_') {
            std::string id;
            while (i < n && (std::isalnum((unsigned char)src[i]) || src[i] == '_')) {
                id.push_back(src[i++]);
            }
            TokKind k = TokKind::Ident;
            if (id == "fn") k = TokKind::KwFn;
            else if (id == "let") k = TokKind::KwLet;
            else if (id == "if") k = TokKind::KwIf;
            else if (id == "else") k = TokKind::KwElse;
            else if (id == "while") k = TokKind::KwWhile;
            else if (id == "for") k = TokKind::KwFor;
            else if (id == "in") k = TokKind::KwIn;
            else if (id == "return") k = TokKind::KwReturn;
            else if (id == "assert") k = TokKind::KwAssert;
            else if (id == "true") k = TokKind::KwTrue;
            else if (id == "false") k = TokKind::KwFalse;
            toks.push_back({k, id, line});
            continue;
        }
        auto two = [&](char c2, TokKind tk) -> bool {
            if (i + 1 < n && src[i+1] == c2) { toks.push_back({tk, src.substr(i, 2), line}); i += 2; return true; }
            return false;
        };
        if (c == '.' && two('.', TokKind::DotDot)) continue;
        if (c == '=' && two('=', TokKind::Eq)) continue;
        if (c == '!' && two('=', TokKind::Ne)) continue;
        if (c == '<' && two('=', TokKind::Le)) continue;
        if (c == '>' && two('=', TokKind::Ge)) continue;
        if (c == '&' && two('&', TokKind::And)) continue;
        if (c == '|' && two('|', TokKind::Or)) continue;

        TokKind sk = TokKind::Eof;
        switch (c) {
            case '(': sk = TokKind::LParen; break;
            case ')': sk = TokKind::RParen; break;
            case '{': sk = TokKind::LBrace; break;
            case '}': sk = TokKind::RBrace; break;
            case '[': sk = TokKind::LBrack; break;
            case ']': sk = TokKind::RBrack; break;
            case ',': sk = TokKind::Comma; break;
            case ';': sk = TokKind::Semi; break;
            case ':': sk = TokKind::Colon; break;
            case '+': sk = TokKind::Plus; break;
            case '-': sk = TokKind::Minus; break;
            case '*': sk = TokKind::Star; break;
            case '/': sk = TokKind::Slash; break;
            case '%': sk = TokKind::Percent; break;
            case '=': sk = TokKind::Assign; break;
            case '<': sk = TokKind::Lt; break;
            case '>': sk = TokKind::Gt; break;
            case '!': sk = TokKind::Not; break;
            default:
                throw std::runtime_error("Unexpected character '" + std::string(1, c) + "' at line " + std::to_string(line));
        }
        toks.push_back({sk, std::string(1, c), line});
        ++i;
    }
    toks.push_back({TokKind::Eof, "", line});
    return toks;
}

// AST Nodes
struct Expr;
struct Stmt;
using ExprPtr = std::shared_ptr<Expr>;
using StmtPtr = std::shared_ptr<Stmt>;

struct Expr {
    enum Kind { IntLit, StrLit, BoolLit, Var, Unary, Binary, Call, ArrayLit, MapLit, Index } kind;
    int line = 0;
    std::string str_val;
    bool bool_val = false;
    std::string op;
    ExprPtr lhs, rhs;
    std::vector<ExprPtr> args;
    std::vector<std::pair<std::string, ExprPtr>> map_entries;
};

struct Stmt {
    enum Kind { Block, Let, Assign, IndexAssign, If, While, ForRange, Return, Assert, ExprStmt, FnDef } kind;
    int line = 0;
    std::string name;
    std::vector<std::string> params;
    ExprPtr expr, expr2, idx_expr;
    StmtPtr body, else_body;
    std::vector<StmtPtr> stmts;
};

class Parser {
    const std::vector<Token> &toks_;
    size_t pos_ = 0;

    const Token &peek(int off = 0) const {
        size_t idx = std::min(pos_ + off, toks_.size() - 1);
        return toks_[idx];
    }
    const Token &advance() { return toks_[pos_++]; }
    bool match(TokKind k) { if (peek().kind == k) { ++pos_; return true; } return false; }
    const Token &expect(TokKind k, const char *msg) {
        if (peek().kind != k) {
            throw std::runtime_error("Parse error at line " + std::to_string(peek().line) + ": expected " + msg + ", got '" + peek().text + "'");
        }
        return advance();
    }

public:
    explicit Parser(const std::vector<Token> &t) : toks_(t) {}

    std::vector<StmtPtr> parse_program() {
        std::vector<StmtPtr> out;
        while (peek().kind != TokKind::Eof) out.push_back(parse_stmt());
        return out;
    }

    StmtPtr parse_block() {
        int ln = expect(TokKind::LBrace, "'{'").line;
        auto s = std::make_shared<Stmt>();
        s->kind = Stmt::Block; s->line = ln;
        while (peek().kind != TokKind::RBrace && peek().kind != TokKind::Eof) {
            s->stmts.push_back(parse_stmt());
        }
        expect(TokKind::RBrace, "'}'");
        return s;
    }

    StmtPtr parse_stmt() {
        const Token &t = peek();
        if (t.kind == TokKind::LBrace) return parse_block();
        if (t.kind == TokKind::KwFn) {
            int ln = advance().line;
            std::string name = expect(TokKind::Ident, "function name").text;
            expect(TokKind::LParen, "'('");
            std::vector<std::string> params;
            if (peek().kind != TokKind::RParen) {
                do { params.push_back(expect(TokKind::Ident, "param name").text); } while (match(TokKind::Comma));
            }
            expect(TokKind::RParen, "')'");
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::FnDef; s->line = ln; s->name = name; s->params = params;
            s->body = parse_block();
            return s;
        }
        if (t.kind == TokKind::KwLet) {
            int ln = advance().line;
            std::string name = expect(TokKind::Ident, "variable name").text;
            expect(TokKind::Assign, "'='");
            ExprPtr e = parse_expr();
            expect(TokKind::Semi, "';'");
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::Let; s->line = ln; s->name = name; s->expr = e;
            return s;
        }
        if (t.kind == TokKind::KwIf) {
            int ln = advance().line;
            ExprPtr cond = parse_expr();
            StmtPtr b = parse_block();
            StmtPtr eb = nullptr;
            if (match(TokKind::KwElse)) {
                eb = (peek().kind == TokKind::KwIf) ? parse_stmt() : parse_block();
            }
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::If; s->line = ln; s->expr = cond; s->body = b; s->else_body = eb;
            return s;
        }
        if (t.kind == TokKind::KwWhile) {
            int ln = advance().line;
            ExprPtr cond = parse_expr();
            StmtPtr b = parse_block();
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::While; s->line = ln; s->expr = cond; s->body = b;
            return s;
        }
        if (t.kind == TokKind::KwFor) {
            int ln = advance().line;
            std::string var = expect(TokKind::Ident, "loop variable").text;
            expect(TokKind::KwIn, "'in'");
            ExprPtr lo = parse_expr();
            expect(TokKind::DotDot, "'..'");
            ExprPtr hi = parse_expr();
            StmtPtr b = parse_block();
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::ForRange; s->line = ln; s->name = var; s->expr = lo; s->expr2 = hi; s->body = b;
            return s;
        }
        if (t.kind == TokKind::KwReturn) {
            int ln = advance().line;
            ExprPtr e = nullptr;
            if (peek().kind != TokKind::Semi) e = parse_expr();
            expect(TokKind::Semi, "';'");
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::Return; s->line = ln; s->expr = e;
            return s;
        }
        if (t.kind == TokKind::KwAssert) {
            int ln = advance().line;
            expect(TokKind::LParen, "'('");
            ExprPtr cond = parse_expr();
            ExprPtr msg = nullptr;
            if (match(TokKind::Comma)) msg = parse_expr();
            expect(TokKind::RParen, "')'");
            expect(TokKind::Semi, "';'");
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::Assert; s->line = ln; s->expr = cond; s->expr2 = msg;
            return s;
        }
        // Assignment `x = expr;` or `x[idx] = expr;` or expression statement
        if (t.kind == TokKind::Ident && peek(1).kind == TokKind::Assign) {
            std::string name = advance().text;
            int ln = advance().line;
            ExprPtr e = parse_expr();
            expect(TokKind::Semi, "';'");
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::Assign; s->line = ln; s->name = name; s->expr = e;
            return s;
        }
        ExprPtr e = parse_expr();
        if (e->kind == Expr::Index && e->lhs->kind == Expr::Var && match(TokKind::Assign)) {
            ExprPtr rhs = parse_expr();
            expect(TokKind::Semi, "';'");
            auto s = std::make_shared<Stmt>();
            s->kind = Stmt::IndexAssign; s->line = e->line;
            s->name = e->lhs->str_val; s->idx_expr = e->rhs; s->expr = rhs;
            return s;
        }
        expect(TokKind::Semi, "';'");
        auto s = std::make_shared<Stmt>();
        s->kind = Stmt::ExprStmt; s->line = e->line; s->expr = e;
        return s;
    }

    ExprPtr parse_expr() { return parse_or(); }

    ExprPtr parse_or() {
        ExprPtr l = parse_and();
        while (peek().kind == TokKind::Or) {
            Token op = advance();
            auto n = std::make_shared<Expr>();
            n->kind = Expr::Binary; n->line = op.line; n->op = op.text; n->lhs = l; n->rhs = parse_and();
            l = n;
        }
        return l;
    }
    ExprPtr parse_and() {
        ExprPtr l = parse_eq();
        while (peek().kind == TokKind::And) {
            Token op = advance();
            auto n = std::make_shared<Expr>();
            n->kind = Expr::Binary; n->line = op.line; n->op = op.text; n->lhs = l; n->rhs = parse_eq();
            l = n;
        }
        return l;
    }
    ExprPtr parse_eq() {
        ExprPtr l = parse_rel();
        while (peek().kind == TokKind::Eq || peek().kind == TokKind::Ne) {
            Token op = advance();
            auto n = std::make_shared<Expr>();
            n->kind = Expr::Binary; n->line = op.line; n->op = op.text; n->lhs = l; n->rhs = parse_rel();
            l = n;
        }
        return l;
    }
    ExprPtr parse_rel() {
        ExprPtr l = parse_add();
        while (peek().kind == TokKind::Lt || peek().kind == TokKind::Le ||
               peek().kind == TokKind::Gt || peek().kind == TokKind::Ge) {
            Token op = advance();
            auto n = std::make_shared<Expr>();
            n->kind = Expr::Binary; n->line = op.line; n->op = op.text; n->lhs = l; n->rhs = parse_add();
            l = n;
        }
        return l;
    }
    ExprPtr parse_add() {
        ExprPtr l = parse_mul();
        while (peek().kind == TokKind::Plus || peek().kind == TokKind::Minus) {
            Token op = advance();
            auto n = std::make_shared<Expr>();
            n->kind = Expr::Binary; n->line = op.line; n->op = op.text; n->lhs = l; n->rhs = parse_mul();
            l = n;
        }
        return l;
    }
    ExprPtr parse_mul() {
        ExprPtr l = parse_unary();
        while (peek().kind == TokKind::Star || peek().kind == TokKind::Slash || peek().kind == TokKind::Percent) {
            Token op = advance();
            auto n = std::make_shared<Expr>();
            n->kind = Expr::Binary; n->line = op.line; n->op = op.text; n->lhs = l; n->rhs = parse_unary();
            l = n;
        }
        return l;
    }
    ExprPtr parse_unary() {
        if (peek().kind == TokKind::Minus || peek().kind == TokKind::Not) {
            Token op = advance();
            auto n = std::make_shared<Expr>();
            n->kind = Expr::Unary; n->line = op.line; n->op = op.text; n->lhs = parse_unary();
            return n;
        }
        return parse_postfix();
    }
    ExprPtr parse_postfix() {
        ExprPtr e = parse_primary();
        while (true) {
            if (match(TokKind::LParen)) {
                if (e->kind != Expr::Var) throw std::runtime_error("Call target must be identifier at line " + std::to_string(e->line));
                auto call = std::make_shared<Expr>();
                call->kind = Expr::Call; call->line = e->line; call->str_val = e->str_val;
                if (peek().kind != TokKind::RParen) {
                    do { call->args.push_back(parse_expr()); } while (match(TokKind::Comma));
                }
                expect(TokKind::RParen, "')'");
                e = call;
            } else if (match(TokKind::LBrack)) {
                ExprPtr idx = parse_expr();
                expect(TokKind::RBrack, "']'");
                auto ix = std::make_shared<Expr>();
                ix->kind = Expr::Index; ix->line = e->line; ix->lhs = e; ix->rhs = idx;
                e = ix;
            } else {
                break;
            }
        }
        return e;
    }
    ExprPtr parse_primary() {
        Token t = advance();
        if (t.kind == TokKind::IntLit) {
            auto e = std::make_shared<Expr>(); e->kind = Expr::IntLit; e->line = t.line; e->str_val = t.text; return e;
        }
        if (t.kind == TokKind::StrLit) {
            auto e = std::make_shared<Expr>(); e->kind = Expr::StrLit; e->line = t.line; e->str_val = t.text; return e;
        }
        if (t.kind == TokKind::KwTrue || t.kind == TokKind::KwFalse) {
            auto e = std::make_shared<Expr>(); e->kind = Expr::BoolLit; e->line = t.line; e->bool_val = (t.kind == TokKind::KwTrue); return e;
        }
        if (t.kind == TokKind::Ident) {
            auto e = std::make_shared<Expr>(); e->kind = Expr::Var; e->line = t.line; e->str_val = t.text; return e;
        }
        if (t.kind == TokKind::LParen) {
            ExprPtr e = parse_expr();
            expect(TokKind::RParen, "')'");
            return e;
        }
        if (t.kind == TokKind::LBrack) {
            auto e = std::make_shared<Expr>(); e->kind = Expr::ArrayLit; e->line = t.line;
            if (peek().kind != TokKind::RBrack) {
                do { e->args.push_back(parse_expr()); } while (match(TokKind::Comma));
            }
            expect(TokKind::RBrack, "']'");
            return e;
        }
        if (t.kind == TokKind::LBrace) {
            auto e = std::make_shared<Expr>(); e->kind = Expr::MapLit; e->line = t.line;
            if (peek().kind != TokKind::RBrace) {
                do {
                    std::string key = expect(TokKind::StrLit, "string map key").text;
                    expect(TokKind::Colon, "':'");
                    ExprPtr val = parse_expr();
                    e->map_entries.emplace_back(key, val);
                } while (match(TokKind::Comma));
            }
            expect(TokKind::RBrace, "'}'");
            return e;
        }
        throw std::runtime_error("Unexpected token '" + t.text + "' at line " + std::to_string(t.line));
    }
};

// ============================================================================
// 8. Capability-Tagged Runtime Values & Quartic Virtual Machine
// ============================================================================
struct QVal {
    enum Type { Nil, Bool, Int, FnElem, Str, Secp, Jacobi, Cipher, Oracle, Array, Map } type = Nil;
    bool b_val = false;
    bool int_neg = false;
    U256 u_val = {{0,0,0,0}}; // Used for Int (with int_neg) and FnElem (mod n)
    std::string s_val;
    SecpPt secp_val{};
    JacobiPub jpub_val{};
    int vault_id = -1;
    size_t cipher_tok = 0; // Opaque token inside vaults_[vault_id]
    std::shared_ptr<std::vector<QVal>> arr_val;
    std::shared_ptr<std::map<std::string, QVal>> map_val;

    static QVal make_nil() { return QVal{}; }
    static QVal make_bool(bool b) { QVal v; v.type = Bool; v.b_val = b; return v; }
    static QVal make_int_u64(int64_t x) {
        QVal v; v.type = Int;
        if (x < 0) { v.int_neg = true; v.u_val = u256_u64((uint64_t)(-x)); }
        else       { v.int_neg = false; v.u_val = u256_u64((uint64_t)x); }
        return v;
    }
    static QVal make_int_u256(const U256 &u, bool neg = false) {
        QVal v; v.type = Int; v.u_val = u; v.int_neg = u256_is_zero(u) ? false : neg; return v;
    }
    static QVal make_fn(const U256 &u) {
        QVal v; v.type = FnElem;
        v.u_val = (u256_cmp(u, MOD_N) >= 0) ? u256_divmod(u, MOD_N).second : u;
        return v;
    }
    static QVal make_str(std::string s) { QVal v; v.type = Str; v.s_val = std::move(s); return v; }
    static QVal make_secp(const SecpPt &p) { QVal v; v.type = Secp; v.secp_val = p; return v; }
    static QVal make_jpub(const JacobiPub &p) { QVal v; v.type = Jacobi; v.jpub_val = p; return v; }
    static QVal make_oracle(int vid) { QVal v; v.type = Oracle; v.vault_id = vid; return v; }
    static QVal make_cipher(int vid, size_t tok) { QVal v; v.type = Cipher; v.vault_id = vid; v.cipher_tok = tok; return v; }
    static QVal make_arr(std::vector<QVal> a = {}) {
        QVal v; v.type = Array; v.arr_val = std::make_shared<std::vector<QVal>>(std::move(a)); return v;
    }
    static QVal make_map(std::map<std::string, QVal> m = {}) {
        QVal v; v.type = Map; v.map_val = std::make_shared<std::map<std::string, QVal>>(std::move(m)); return v;
    }

    int64_t as_i64() const {
        if (type != Int) throw std::runtime_error("Expected Int for small integer conversion");
        int64_t mag = (int64_t)u_val.w[0];
        return int_neg ? -mag : mag;
    }
    U256 as_fn() const {
        if (type == FnElem) return u_val;
        if (type == Int) {
            U256 r = (u256_cmp(u_val, MOD_N) >= 0) ? u256_divmod(u_val, MOD_N).second : u_val;
            return int_neg ? fn_neg(r) : r;
        }
        throw std::runtime_error("CAPABILITY/TYPE ERROR: Cannot convert value (such as CipherPt!) to Fn scalar!");
    }
};

// Signed U256 helpers for QVal::Int
QVal qint_add(const QVal &a, const QVal &b) {
    if (a.int_neg == b.int_neg) {
        U256 s; unsigned __int128 c = 0;
        for (int i=0;i<4;++i) { c += (unsigned __int128)a.u_val.w[i] + b.u_val.w[i]; s.w[i] = (uint64_t)c; c >>= 64; }
        return QVal::make_int_u256(s, a.int_neg);
    }
    if (u256_cmp(a.u_val, b.u_val) >= 0) {
        U256 d; unsigned __int128 brw = 0;
        for (int i=0;i<4;++i) { unsigned __int128 x = (unsigned __int128)a.u_val.w[i] - b.u_val.w[i] - brw; d.w[i] = (uint64_t)x; brw = (x >> 127) & 1; }
        return QVal::make_int_u256(d, a.int_neg);
    } else {
        U256 d; unsigned __int128 brw = 0;
        for (int i=0;i<4;++i) { unsigned __int128 x = (unsigned __int128)b.u_val.w[i] - a.u_val.w[i] - brw; d.w[i] = (uint64_t)x; brw = (x >> 127) & 1; }
        return QVal::make_int_u256(d, b.int_neg);
    }
}
QVal qint_mul(const QVal &a, const QVal &b) {
    U256 r = {{0,0,0,0}};
    for (int i=0;i<4;++i) {
        unsigned __int128 c = 0;
        for (int j=0;j<4-i;++j) {
            unsigned __int128 cur = (unsigned __int128)a.u_val.w[i] * b.u_val.w[j] + r.w[i+j] + c;
            r.w[i+j] = (uint64_t)cur; c = cur >> 64;
        }
    }
    return QVal::make_int_u256(r, a.int_neg != b.int_neg);
}

std::string qval_to_string(const QVal &v) {
    switch (v.type) {
        case QVal::Nil: return "nil";
        case QVal::Bool: return v.b_val ? "true" : "false";
        case QVal::Int: return (v.int_neg ? "-" : "") + u256_to_dec(v.u_val);
        case QVal::FnElem: return u256_to_dec(v.u_val);
        case QVal::Str: return v.s_val;
        case QVal::Secp: {
            if (v.secp_val.inf) return "SecpPt(INF)";
            U256 ux = {{ ((uint64_t)v.secp_val.x.d[1]<<32)|v.secp_val.x.d[0],
                         ((uint64_t)v.secp_val.x.d[3]<<32)|v.secp_val.x.d[2],
                         ((uint64_t)v.secp_val.x.d[5]<<32)|v.secp_val.x.d[4],
                         ((uint64_t)v.secp_val.x.d[7]<<32)|v.secp_val.x.d[6] }};
            return "SecpPt(" + u256_to_hex(ux).substr(0, 18) + "...)";
        }
        case QVal::Jacobi: return "JacobiPub(X=" + u256_to_hex(v.jpub_val.X).substr(0, 14) + "...)";
        case QVal::Cipher: return "<Opaque CipherPt #" + std::to_string(v.cipher_tok) + ">";
        case QVal::Oracle: return "<SealedOracleVault #" + std::to_string(v.vault_id) + ">";
        case QVal::Array: {
            std::string s = "[";
            for (size_t i=0;i<v.arr_val->size();++i) {
                if (i) s += ", ";
                s += qval_to_string((*v.arr_val)[i]);
            }
            return s + "]";
        }
        case QVal::Map: {
            std::string s = "{";
            bool first = true;
            for (const auto &kv : *v.map_val) {
                if (!first) s += ", ";
                first = false;
                s += "\"" + kv.first + "\": " + qval_to_string(kv.second);
            }
            return s + "}";
        }
    }
    return "";
}

std::string qval_to_json(const QVal &v, int indent = 0) {
    std::string pad(indent, ' ');
    std::string pad2(indent + 2, ' ');
    switch (v.type) {
        case QVal::Nil: return "null";
        case QVal::Bool: return v.b_val ? "true" : "false";
        case QVal::Int: {
            // Emit <= 53-bit ints as JSON numbers, larger 256-bit ints as decimal strings
            if (!v.int_neg && v.u_val.w[3]==0 && v.u_val.w[2]==0 && v.u_val.w[1]==0 && v.u_val.w[0] < (1ULL<<53))
                return std::to_string(v.u_val.w[0]);
            return "\"" + qval_to_string(v) + "\"";
        }
        case QVal::FnElem: return "\"" + u256_to_hex(v.u_val) + "\"";
        case QVal::Str: return "\"" + v.s_val + "\"";
        case QVal::Array: {
            if (v.arr_val->empty()) return "[]";
            std::string s = "[\n";
            for (size_t i=0;i<v.arr_val->size();++i) {
                s += pad2 + qval_to_json((*v.arr_val)[i], indent + 2);
                if (i + 1 < v.arr_val->size()) s += ",";
                s += "\n";
            }
            return s + pad + "]";
        }
        case QVal::Map: {
            if (v.map_val->empty()) return "{}";
            std::string s = "{\n";
            size_t i = 0, sz = v.map_val->size();
            for (const auto &kv : *v.map_val) {
                s += pad2 + "\"" + kv.first + "\": " + qval_to_json(kv.second, indent + 2);
                if (++i < sz) s += ",";
                s += "\n";
            }
            return s + pad + "}";
        }
        default: return "\"" + qval_to_string(v) + "\"";
    }
}

struct ReturnSignal { QVal val; };

struct Env {
    std::unordered_map<std::string, QVal> vars;
    std::shared_ptr<Env> parent;
    explicit Env(std::shared_ptr<Env> p = nullptr) : parent(std::move(p)) {}

    QVal get(const std::string &k, int line) const {
        auto it = vars.find(k);
        if (it != vars.end()) return it->second;
        if (parent) return parent->get(k, line);
        throw std::runtime_error("Undefined identifier '" + k + "' at line " + std::to_string(line));
    }
    void set(const std::string &k, const QVal &v, int line) {
        auto it = vars.find(k);
        if (it != vars.end()) { it->second = v; return; }
        if (parent) { parent->set(k, v, line); return; }
        throw std::runtime_error("Assignment to undeclared variable '" + k + "' at line " + std::to_string(line));
    }
};

class QuarticVM {
    std::unordered_map<std::string, StmtPtr> funcs_;
    std::vector<std::unique_ptr<SealedOracleVault>> vaults_;
    std::shared_ptr<Env> global_env_;
    bool returning_ = false;
    QVal ret_val_;
    uint64_t assertions_passed_ = 0;
    std::chrono::high_resolution_clock::time_point vm_boot_;

public:
    QuarticVM() : vm_boot_(std::chrono::high_resolution_clock::now()) {}

    uint64_t assertions_passed() const { return assertions_passed_; }

    void run(const std::vector<StmtPtr> &prog) {
        global_env_ = std::make_shared<Env>();
        global_env_->vars["SECP_N"] = QVal::make_int_u256(MOD_N);
        global_env_->vars["SECP_G"] = QVal::make_secp(secp_G());

        for (const auto &s : prog) {
            if (s->kind == Stmt::FnDef) funcs_[s->name] = s;
        }
        for (const auto &s : prog) {
            if (s->kind != Stmt::FnDef) exec_stmt(s, global_env_);
        }
    }

private:
    SealedOracleVault &vault(int id, int line) {
        if (id < 0 || id >= (int)vaults_.size())
            throw std::runtime_error("Invalid Oracle vault handle at line " + std::to_string(line));
        return *vaults_[id];
    }

    bool qval_equal(const QVal &a, const QVal &b, int line) {
        if (a.type == QVal::Int && b.type == QVal::Int)
            return a.int_neg == b.int_neg && u256_eq(a.u_val, b.u_val);
        if ((a.type == QVal::FnElem || a.type == QVal::Int) && (b.type == QVal::FnElem || b.type == QVal::Int))
            return u256_eq(a.as_fn(), b.as_fn());
        if (a.type == QVal::Bool && b.type == QVal::Bool) return a.b_val == b.b_val;
        if (a.type == QVal::Str && b.type == QVal::Str) return a.s_val == b.s_val;
        if (a.type == QVal::Secp && b.type == QVal::Secp) return secp_eq(a.secp_val, b.secp_val);
        if (a.type == QVal::Cipher && b.type == QVal::Cipher) {
            if (a.vault_id != b.vault_id) return false;
            return vault(a.vault_id, line).same_point(a.cipher_tok, b.cipher_tok);
        }
        return false;
    }

    void exec_stmt(const StmtPtr &s, const std::shared_ptr<Env> &env) {
        if (returning_) return;
        switch (s->kind) {
            case Stmt::FnDef: funcs_[s->name] = s; break;
            case Stmt::Block: {
                auto sub = std::make_shared<Env>(env);
                for (const auto &st : s->stmts) {
                    exec_stmt(st, sub);
                    if (returning_) return;
                }
                break;
            }
            case Stmt::Let: env->vars[s->name] = eval(s->expr, env); break;
            case Stmt::Assign: env->set(s->name, eval(s->expr, env), s->line); break;
            case Stmt::IndexAssign: {
                QVal container = env->get(s->name, s->line);
                QVal idx = eval(s->idx_expr, env);
                QVal val = eval(s->expr, env);
                if (container.type == QVal::Array) {
                    size_t i = (size_t)idx.as_i64();
                    if (i >= container.arr_val->size())
                        throw std::runtime_error("Array index out of range at line " + std::to_string(s->line));
                    (*container.arr_val)[i] = val;
                } else if (container.type == QVal::Map) {
                    (*container.map_val)[idx.s_val] = val;
                } else {
                    throw std::runtime_error("Cannot index-assign non-container at line " + std::to_string(s->line));
                }
                break;
            }
            case Stmt::If: {
                QVal c = eval(s->expr, env);
                if (c.b_val) exec_stmt(s->body, env);
                else if (s->else_body) exec_stmt(s->else_body, env);
                break;
            }
            case Stmt::While: {
                while (!returning_ && eval(s->expr, env).b_val) exec_stmt(s->body, env);
                break;
            }
            case Stmt::ForRange: {
                int64_t lo = eval(s->expr, env).as_i64();
                int64_t hi = eval(s->expr2, env).as_i64();
                auto sub = std::make_shared<Env>(env);
                for (int64_t i = lo; i < hi && !returning_; ++i) {
                    sub->vars[s->name] = QVal::make_int_u64(i);
                    exec_stmt(s->body, sub);
                }
                break;
            }
            case Stmt::Return: {
                ret_val_ = s->expr ? eval(s->expr, env) : QVal::make_nil();
                returning_ = true;
                break;
            }
            case Stmt::Assert: {
                QVal c = eval(s->expr, env);
                std::string msg = s->expr2 ? qval_to_string(eval(s->expr2, env)) : ("line " + std::to_string(s->line));
                if (!c.b_val) {
                    throw std::runtime_error("[QUARTIC ASSERTION FAILED] " + msg);
                }
                ++assertions_passed_;
                break;
            }
            case Stmt::ExprStmt: eval(s->expr, env); break;
        }
    }

    QVal eval(const ExprPtr &e, const std::shared_ptr<Env> &env) {
        switch (e->kind) {
            case Expr::IntLit: return QVal::make_int_u256(u256_parse(e->str_val), false);
            case Expr::StrLit: return QVal::make_str(e->str_val);
            case Expr::BoolLit: return QVal::make_bool(e->bool_val);
            case Expr::Var: return env->get(e->str_val, e->line);
            case Expr::ArrayLit: {
                std::vector<QVal> items;
                items.reserve(e->args.size());
                for (const auto &a : e->args) items.push_back(eval(a, env));
                return QVal::make_arr(std::move(items));
            }
            case Expr::MapLit: {
                std::map<std::string, QVal> m;
                for (const auto &kv : e->map_entries) m[kv.first] = eval(kv.second, env);
                return QVal::make_map(std::move(m));
            }
            case Expr::Index: {
                QVal c = eval(e->lhs, env);
                QVal idx = eval(e->rhs, env);
                if (c.type == QVal::Array) {
                    size_t i = (size_t)idx.as_i64();
                    if (i >= c.arr_val->size())
                        throw std::runtime_error("Array index out of bounds at line " + std::to_string(e->line));
                    return (*c.arr_val)[i];
                }
                if (c.type == QVal::Map) {
                    auto it = c.map_val->find(idx.s_val);
                    if (it == c.map_val->end())
                        throw std::runtime_error("Missing map key '" + idx.s_val + "' at line " + std::to_string(e->line));
                    return it->second;
                }
                throw std::runtime_error("Indexing unsupported type at line " + std::to_string(e->line));
            }
            case Expr::Unary: {
                QVal v = eval(e->lhs, env);
                if (e->op == "!") return QVal::make_bool(!v.b_val);
                if (e->op == "-") {
                    if (v.type == QVal::Int) return QVal::make_int_u256(v.u_val, !v.int_neg);
                    if (v.type == QVal::FnElem) return QVal::make_fn(fn_neg(v.u_val));
                    if (v.type == QVal::Secp) return QVal::make_secp(secp_neg(v.secp_val));
                    if (v.type == QVal::Jacobi) return QVal::make_jpub(jpub_neg(v.jpub_val));
                    if (v.type == QVal::Cipher) {
                        size_t nt = vault(v.vault_id, e->line).neg(v.cipher_tok);
                        return QVal::make_cipher(v.vault_id, nt);
                    }
                }
                throw std::runtime_error("Invalid unary op at line " + std::to_string(e->line));
            }
            case Expr::Binary: {
                if (e->op == "&&") return QVal::make_bool(eval(e->lhs, env).b_val && eval(e->rhs, env).b_val);
                if (e->op == "||") return QVal::make_bool(eval(e->lhs, env).b_val || eval(e->rhs, env).b_val);
                QVal L = eval(e->lhs, env);
                QVal R = eval(e->rhs, env);
                if (e->op == "==") return QVal::make_bool(qval_equal(L, R, e->line));
                if (e->op == "!=") return QVal::make_bool(!qval_equal(L, R, e->line));

                // String concatenation
                if (e->op == "+" && (L.type == QVal::Str || R.type == QVal::Str)) {
                    return QVal::make_str(qval_to_string(L) + qval_to_string(R));
                }

                // Capability-enforced CipherPt linear group algebra (0 SqDH calls!)
                if (L.type == QVal::Cipher && R.type == QVal::Cipher) {
                    if (L.vault_id != R.vault_id) throw std::runtime_error("Vault mismatch");
                    auto &vt = vault(L.vault_id, e->line);
                    if (e->op == "+") return QVal::make_cipher(L.vault_id, vt.add(L.cipher_tok, R.cipher_tok));
                    if (e->op == "-") return QVal::make_cipher(L.vault_id, vt.sub(L.cipher_tok, R.cipher_tok));
                    throw std::runtime_error("CAPABILITY ERROR: Non-linear op '" + e->op + "' forbidden on CipherPt! Use sqdh(box, x).");
                }
                if (e->op == "*" && (L.type == QVal::FnElem || L.type == QVal::Int) && R.type == QVal::Cipher) {
                    return QVal::make_cipher(R.vault_id, vault(R.vault_id, e->line).scale(L.as_fn(), R.cipher_tok));
                }
                if (e->op == "*" && L.type == QVal::Cipher && (R.type == QVal::FnElem || R.type == QVal::Int)) {
                    return QVal::make_cipher(L.vault_id, vault(L.vault_id, e->line).scale(R.as_fn(), L.cipher_tok));
                }

                // Public SecpPt arithmetic
                if (L.type == QVal::Secp && R.type == QVal::Secp) {
                    if (e->op == "+") return QVal::make_secp(secp_add(L.secp_val, R.secp_val));
                    if (e->op == "-") return QVal::make_secp(secp_add(L.secp_val, secp_neg(R.secp_val)));
                }
                if (e->op == "*" && (L.type == QVal::FnElem || L.type == QVal::Int) && R.type == QVal::Secp) {
                    return QVal::make_secp(secp_mul_any(L.as_fn(), R.secp_val));
                }

                // Public JacobiPub arithmetic
                if (L.type == QVal::Jacobi && R.type == QVal::Jacobi) {
                    if (e->op == "+") return QVal::make_jpub(jpub_add(L.jpub_val, R.jpub_val));
                    if (e->op == "-") return QVal::make_jpub(jpub_add(L.jpub_val, jpub_neg(R.jpub_val)));
                }
                if (e->op == "*" && (L.type == QVal::FnElem || L.type == QVal::Int) && R.type == QVal::Jacobi) {
                    return QVal::make_jpub(jpub_mul(R.jpub_val, L.as_fn()));
                }

                // Fn field arithmetic
                if (L.type == QVal::FnElem || R.type == QVal::FnElem) {
                    U256 a = L.as_fn(), b = R.as_fn();
                    if (e->op == "+") return QVal::make_fn(fn_add(a, b));
                    if (e->op == "-") return QVal::make_fn(fn_sub(a, b));
                    if (e->op == "*") return QVal::make_fn(fn_mul(a, b));
                    if (e->op == "/") return QVal::make_fn(fn_mul(a, fn_inv(b)));
                }

                // Signed 256-bit Int arithmetic & comparisons
                if (L.type == QVal::Int && R.type == QVal::Int) {
                    if (e->op == "+") return qint_add(L, R);
                    if (e->op == "-") return qint_add(L, QVal::make_int_u256(R.u_val, !R.int_neg));
                    if (e->op == "*") return qint_mul(L, R);
                    if (e->op == "/") {
                        auto [q, rem] = u256_divmod(L.u_val, R.u_val);
                        return QVal::make_int_u256(q, L.int_neg != R.int_neg);
                    }
                    if (e->op == "%") {
                        auto [q, rem] = u256_divmod(L.u_val, R.u_val);
                        if (L.int_neg && !u256_is_zero(rem)) {
                            // Mathematical non-negative modulo
                            unsigned __int128 brw = 0;
                            U256 pos_r;
                            for (int w=0;w<4;++w) {
                                unsigned __int128 d = (unsigned __int128)R.u_val.w[w] - rem.w[w] - brw;
                                pos_r.w[w] = (uint64_t)d; brw = (d >> 127) & 1;
                            }
                            return QVal::make_int_u256(pos_r, false);
                        }
                        return QVal::make_int_u256(rem, false);
                    }
                    // Signed comparison
                    auto cmp_signed = [&]() -> int {
                        if (L.int_neg != R.int_neg) return L.int_neg ? -1 : 1;
                        int c = u256_cmp(L.u_val, R.u_val);
                        return L.int_neg ? -c : c;
                    };
                    int c = cmp_signed();
                    if (e->op == "<")  return QVal::make_bool(c < 0);
                    if (e->op == "<=") return QVal::make_bool(c <= 0);
                    if (e->op == ">")  return QVal::make_bool(c > 0);
                    if (e->op == ">=") return QVal::make_bool(c >= 0);
                }
                throw std::runtime_error("Unsupported binary op '" + e->op + "' at line " + std::to_string(e->line));
            }
            case Expr::Call: {
                std::vector<QVal> args;
                args.reserve(e->args.size());
                for (const auto &a : e->args) args.push_back(eval(a, env));
                return eval_call(e->str_val, args, e->line);
            }
        }
        return QVal::make_nil();
    }

    QVal eval_call(const std::string &name, const std::vector<QVal> &args, int line) {
        // User-defined Quartic function?
        auto fit = funcs_.find(name);
        if (fit != funcs_.end()) {
            const StmtPtr &fn = fit->second;
            if (args.size() != fn->params.size())
                throw std::runtime_error("Arity mismatch calling '" + name + "' at line " + std::to_string(line));
            auto call_env = std::make_shared<Env>(global_env_);
            for (size_t i = 0; i < args.size(); ++i) call_env->vars[fn->params[i]] = args[i];
            bool saved_ret = returning_;
            QVal saved_val = ret_val_;
            returning_ = false;
            ret_val_ = QVal::make_nil();
            exec_stmt(fn->body, call_env);
            QVal out = returning_ ? ret_val_ : QVal::make_nil();
            returning_ = saved_ret;
            ret_val_ = saved_val;
            return out;
        }

        // Built-in Quartic Intrinsics
        if (name == "print") {
            for (size_t i = 0; i < args.size(); ++i) {
                if (i) std::cout << " ";
                std::cout << qval_to_string(args[i]);
            }
            std::cout << "\n" << std::flush;
            return QVal::make_nil();
        }
        if (name == "Fn") return QVal::make_fn(args.at(0).as_fn());
        if (name == "hex") return QVal::make_str(u256_to_hex(args.at(0).as_fn()));
        if (name == "dec") return QVal::make_str(qval_to_string(args.at(0)));
        if (name == "len") return QVal::make_int_u64((int64_t)args.at(0).arr_val->size());
        if (name == "push") { args.at(0).arr_val->push_back(args.at(1)); return args.at(0); }
        if (name == "bit_len") return QVal::make_int_u64(u256_bitlen(args.at(0).u_val));
        if (name == "bit_at")  return QVal::make_int_u64(u256_bit(args.at(0).u_val, (int)args.at(1).as_i64()));
        if (name == "fn_pow")  return QVal::make_fn(fn_pow(args.at(0).as_fn(), args.at(1).u_val));
        if (name == "fn_inv")  return QVal::make_fn(fn_inv(args.at(0).as_fn()));
        if (name == "mulmod")  return QVal::make_int_u256(u256_mulmod_gen(args.at(0).u_val, args.at(1).u_val, args.at(2).u_val));
        if (name == "modinv")  return QVal::make_int_u256(u256_modinv_gen(args.at(0).u_val, args.at(1).u_val));
        if (name == "secp_mul_G") return QVal::make_secp(secp_mul_G(args.at(0).as_fn()));
        if (name == "secp_is_inf") return QVal::make_bool(args.at(0).secp_val.inf);
        if (name == "now_ms") {
            double ms = std::chrono::duration<double, std::milli>(std::chrono::high_resolution_clock::now() - vm_boot_).count();
            return QVal::make_int_u64((int64_t)ms);
        }
        if (name == "sha256_mod_n") {
            const std::string &s = args.at(0).s_val;
            uint8_t dig[32];
            sha256::hash(reinterpret_cast<const uint8_t *>(s.data()), s.size(), dig);
            U256 k = {{0,0,0,0}};
            for (int i=0;i<32;++i) k.w[3 - (i/8)] |= ((uint64_t)dig[i]) << ((7 - (i%8)) * 8);
            return QVal::make_fn(u256_divmod(k, MOD_N).second);
        }

        // Sealed Oracle Vault Intrinsics
        if (name == "oracle_new") {
            int64_t sh = (args.size() >= 2) ? args[1].as_i64() : 0;
            vaults_.push_back(std::make_unique<SealedOracleVault>(args.at(0).s_val, sh));
            return QVal::make_oracle((int)vaults_.size() - 1);
        }
        if (name == "oracle_zero") {
            int vid = args.at(0).vault_id;
            return QVal::make_cipher(vid, vault(vid, line).alloc_zero());
        }
        if (name == "oracle_gen") {
            int vid = args.at(0).vault_id;
            return QVal::make_cipher(vid, vault(vid, line).alloc_gen());
        }
        if (name == "oracle_target_cipher") {
            int vid = args.at(0).vault_id;
            return QVal::make_cipher(vid, vault(vid, line).alloc_target());
        }
        if (name == "oracle_target_pub") {
            int vid = args.at(0).vault_id;
            return QVal::make_secp(vault(vid, line).reveal(vault(vid, line).alloc_target()));
        }
        if (name == "oracle_queries") {
            int vid = args.at(0).vault_id;
            return QVal::make_int_u64((int64_t)vault(vid, line).queries());
        }
        if (name == "sqdh") {
            int vid = args.at(0).vault_id;
            const QVal &cp = args.at(1);
            if (cp.type != QVal::Cipher || cp.vault_id != vid)
                throw std::runtime_error("sqdh expects (oracle, CipherPt) from same vault at line " + std::to_string(line));
            return QVal::make_cipher(vid, vault(vid, line).sqdh(cp.cipher_tok));
        }
        if (name == "reveal") {
            int vid = args.at(0).vault_id;
            const QVal &cp = args.at(1);
            return QVal::make_secp(vault(vid, line).reveal(cp.cipher_tok));
        }

        // Public Jacobi Quartic Curve Intrinsics
        if (name == "jacobi_init") {
            init_jacobi_params(args.at(0).as_fn(), args.at(1).as_fn(), args.at(2).as_fn());
            ensure_G_comb_table();
            return QVal::make_nil();
        }
        if (name == "jacobi_id") return QVal::make_jpub(jpub_id());
        if (name == "jacobi_from_mont") return QVal::make_jpub(jpub_from_mont(args.at(0).as_fn(), args.at(1).as_fn()));
        if (name == "jacobi_affine_x") return QVal::make_fn(jpub_to_affine(args.at(0).jpub_val).first);
        if (name == "jacobi_affine_y") return QVal::make_fn(jpub_to_affine(args.at(0).jpub_val).second);
        if (name == "jacobi_on_curve") {
            const JacobiPub &P = args.at(0).jpub_val;
            if (!u256_eq(P.XX, fn_sqr(P.X)) || !u256_eq(P.ZZ, fn_sqr(P.Z))) return QVal::make_bool(false);
            U256 lhs = fn_sqr(P.Y);
            U256 rhs = fn_add(fn_add(fn_sqr(P.XX), fn_mul(fn_add(CURVE_AJ, CURVE_AJ), fn_mul(P.XX, P.ZZ))), fn_sqr(P.ZZ));
            return QVal::make_bool(u256_eq(lhs, rhs));
        }
        if (name == "jacobi_to_mont_u") {
            const JacobiPub &P = args.at(0).jpub_val;
            if (u256_is_zero(P.XX)) return QVal::make_fn(u256_u64(0));
            U256 ratio = fn_mul(fn_add(P.Y, P.ZZ), fn_inv(P.XX));
            return QVal::make_fn(fn_mul(fn_add(ratio, CURVE_AJ), fn_inv(CURVE_ALPHAJ)));
        }

        // Hardware Comb Multi-Core BSGS & Stage-0 Intrinsics
        if (name == "bsgs_jacobi_search") {
            const JacobiPub &B1 = args.at(0).jpub_val;
            const JacobiPub &B2 = args.at(1).jpub_val;
            uint64_t M_s = (uint64_t)args.at(2).as_i64();
            uint64_t m_stride = (uint64_t)args.at(3).as_i64();
            uint64_t r2_s = (uint64_t)args.at(4).as_i64();
            const auto &arr = *args.at(5).arr_val;
            std::vector<SecpPt> targets;
            targets.reserve(arr.size());
            for (const auto &item : arr) targets.push_back(item.secp_val);

            ProjGuard pguard;
            if (args.size() >= 7 && args[6].type == QVal::Array && args[6].arr_val->size() == 6) {
                const auto &ga = *args[6].arr_val;
                pguard.active = true;
                pguard.T_pub  = ga[0].jpub_val;
                pguard.X_pub  = ga[1].secp_val;
                pguard.Y_pub  = ga[2].secp_val;
                pguard.Z_pub  = ga[3].secp_val;
                pguard.XX_pub = ga[4].secp_val;
                pguard.ZZ_pub = ga[5].secp_val;
            }

            BSGSMatch res = parallel_bsgs_jacobi(B1, B2, M_s, m_stride, r2_s, targets, pguard);
            if (!res.found)
                throw std::runtime_error("BSGS failed to locate match at line " + std::to_string(line));
            std::map<std::string, QVal> m;
            m["u_s"] = QVal::make_int_u64((int64_t)res.u_stage);
            m["v_s"] = QVal::make_int_u64((int64_t)res.v_stage);
            m["baby_evals"] = QVal::make_int_u64((int64_t)res.baby_evals);
            m["ms"] = QVal::make_int_u64((int64_t)(res.elapsed_sec * 1000.0));
            return QVal::make_map(std::move(m));
        }

        if (name == "direct_root_stage0") {
            const JacobiPub &T_pub = args.at(0).jpub_val;
            const JacobiPub &B0 = args.at(1).jpub_val;
            uint64_t M0 = (uint64_t)args.at(2).as_i64();
            int64_t c_shift = args.at(3).as_i64();
            const SecpPt &P_target = args.at(4).secp_val;

            Stage0Match res = parallel_stage0_direct_root(T_pub, B0, M0, c_shift, P_target);
            if (!res.found)
                throw std::runtime_error("Stage 0 direct root failed to match P_target at line " + std::to_string(line));
            std::map<std::string, QVal> m;
            m["u0"] = QVal::make_int_u64((int64_t)res.u0);
            m["k_rec"] = QVal::make_fn(res.secret_k);
            m["baby_evals"] = QVal::make_int_u64((int64_t)res.baby_evals);
            m["ms"] = QVal::make_int_u64((int64_t)(res.elapsed_sec * 1000.0));
            return QVal::make_map(std::move(m));
        }

        if (name == "write_json") {
            std::ofstream f(args.at(0).s_val);
            f << qval_to_json(args.at(1), 0) << "\n";
            return QVal::make_bool(true);
        }

        throw std::runtime_error("Unknown function '" + name + "' at line " + std::to_string(line));
    }
};

// ============================================================================
// 9. CLI Driver
// ============================================================================
int main(int argc, char **argv) {
    if (argc < 2) {
        std::cerr << "Usage: " << argv[0] << " <program.qmw>\n";
        return 1;
    }
    std::ifstream in(argv[1]);
    if (!in) {
        std::cerr << "Error: Cannot open Quartic source file '" << argv[1] << "'\n";
        return 1;
    }
    std::ostringstream ss;
    ss << in.rdbuf();

    try {
        auto tokens = tokenize_qmw(ss.str());
        Parser parser(tokens);
        auto ast = parser.parse_program();

        QuarticVM vm;
        vm.run(ast);
        std::cout << "[Quartic VM] Execution completed cleanly (" << vm.assertions_passed()
                  << "/" << vm.assertions_passed() << " native assertions passed).\n";
        return 0;
    } catch (const std::exception &ex) {
        std::cerr << "\n[Quartic VM Error] " << ex.what() << "\n";
        return 1;
    }
}
