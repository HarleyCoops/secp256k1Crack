<div align="center">

# `secp256k1` Concrete Auxiliary-Input Cryptanalysis, `Quartic` (`.qmw`), & `SqDH` Frontier

**From $2^{54.37}$ Free-Base Cheon on Colab Ultra GPUs to a `5,889`-Query Zero-Python Jacobi-Quartic Maurer–Wolf Solver & Lean-Verified $q^{2/5+o(1)}$ Audits**

[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/HarleyCoops/secp256k1Crack/blob/main/cheon_colab/cheon_148bit_colab_ultra.ipynb)
![Language: Quartic (.qmw)](https://img.shields.io/badge/DSL-Quartic%20%28.qmw%29%20C%2B%2B17%20VM-7c3aed)
![Maurer-Wolf: 5,889 SqDH](https://img.shields.io/badge/SqDH%20Reduction-5%2C889%20Queries-059669)
![Cheon: 147.92 Bits](https://img.shields.io/badge/CUDA%20%2B%20OpenMP%20Cheon-147.9245%20Bits%20Aux-2563eb)
![Lean 4: 39 Modules](https://img.shields.io/badge/Lean%204-39%20Proof%20Modules-d97706)

*Code, benchmark certificates, Colab Ultra GPU notebooks, custom `Quartic` (`.qmw`) compiler/VM, Lean 4 proofs, and recovered LaTeX source based on Cassandra A. Heart's paper:*
**"From $2^{54.37}$ Free-Base Cheon to 5,951-Query Jacobi-Quartic Maurer–Wolf: Concrete Auxiliary-Input Cryptanalysis, Spectral Structure, and Cycle-Free GLV-Rho on `secp256k1`"**

[Benchmark Certificates](#benchmark-certificates--verification-status) •
[Certificate Visualization](#certificate-visualization) •
[Colab Ultra GPU Notebook](#google-colab-ultra-gpu-suite-cheon_colab) •
[`Quartic` (`.qmw`) Language](#the-quartic-qmw-language--zero-python-vm) •
[Security Boundary & Lean 4](#security-boundary-audit-can-we-unlock-arbitrary-secp256k1-keys) •
[Future Roadmap](#future-ideas--development-roadmap)

</div>

> [!CAUTION]
> **SCOPE — READ THIS FIRST.** $G$ is the **already-public canonical `secp256k1` generator**, not a recovered secret. **No standalone arbitrary public-key recovery is demonstrated.** Every full 256-bit result below is a **fixed, deterministic, sealed-`SqDH` benchmark** with an explicit oracle and test scalar; Cheon results are **auxiliary-input partial recovery**, not recovery from a public key alone. In standard Bitcoin, Ethereum, ECDSA, and ECDH deployments—where neither `[a^2 mod n]G` nor `[k^d]G` is exposed—unassisted classical security remains **$2^{127.03}$ group operations** ($\mu_6$ cycle-free GLV-rho).

---

## Overview & Cryptanalytic Landscape

This repository investigates **exact concrete complexity** across every known algebraic entry point into `secp256k1` ($E/\mathbb{F}_p : y^2 = x^3 + 7$, prime scalar order $n$):

```mermaid
flowchart TD
    PK["Target secp256k1 Public Key P = [k]G (256-bit secret k)"]

    PK -->|"Regime 1: Black-Box SqDH Oracle ([a]G -> [a^2 mod n]G)"| MW["0M + 8S Jacobi-Quartic Maurer-Wolf (.qmw)"]
    PK -->|"Regime 2: Auxiliary Power Points {[k^d]G}"| CH["CUDA PTX + OpenMP Free-Base Cheon (Colab Ultra)"]
    PK -->|"Regime 3: Standalone Key Only (Zero Oracle)"| SA["Asymmetric 3-List Semaev Audit & GLV-Rho (Lean 4)"]

    MW --> MW_OUT["ORACLE-ASSISTED 256-BIT BENCHMARKS: 5,889 SqDH low-query; 34.31 s fast mode"]
    CH --> CH_OUT["AUXILIARY-INPUT PARTIAL LOG: 147.9245 bits mod (S * q57 * q67)"]
    SA --> SA_OUT["2^127.03 SECURITY INTACT: q^(2/5) gated on theta < 1/8 (< 2^21 ops/call)"]
```

> [!IMPORTANT]
> **Standalone `secp256k1` keys are NOT broken.** The 256-bit Maurer–Wolf reductions and 147.92-bit Cheon partial recovery (`~2^{35.5}` group steps) operate strictly under **synthetic `SqDH` oracle** or **strong-DH auxiliary-input** models. Neither result applies to an arbitrary standalone public key without those additional capabilities.

---

## Benchmark Certificates & Verification Status

The full-key Maurer–Wolf certificates use the deterministic test scalar $k_{\text{bench}} = \operatorname{SHA-256}(\text{"secp256k1-live-q57-cheon-2026"}) \bmod n$ sealed inside an opaque `SqDH` test harness. **The QNR control is the explicit exception:** it uses $k_{\text{bench}} + 3$, not the unshifted scalar.

```text
k_bench = 0x7776a546c23f660c4e35adc67469eeea21ef4abef47a1686a9de7989e20e6dda
```

| Solver / Operating Point | Stack | Model | `Lift+Map` | `Spine` | `Inv+BSGS` | **Total `SqDH`** | Wall Time (Source) | Certificate / Verification Status |
|---|---|---|---:|---:|---:|---:|---:|---|
| **[`Quartic` Low-Query Mode](maurer_wolf_quartic/cert_ultra_low_sqdh_record.json)** | `.qmw` on C++17 12T VM | Sealed `SqDH` | `337` | **`2,551`** | **`3,001`** | **`5,889`** | `864.96 s` (measured) | **Executed live in native C++17 VM:** **256 / 256 b** and `21/21` native assertions passed. |
| Paper Table 3 Baseline (Heart) | Rust + C++ (M1 Max 10C) | Sealed `SqDH` | `337` | `2,613` | `3,001` | `5,951` | `165.62 s` (paper) | Published **256 / 256 b** reference; all 9 stage residues matched bit-for-bit. |
| **[`Quartic` Fast Mode](maurer_wolf_quartic/cert_jacobi_fast.json)** | `.qmw` on C++17 12T VM | Sealed `SqDH` | `337` | `2,551` | `9,785` | **`12,673`** | **`34.31 s`** (measured) | **Executed live in native C++17 VM:** **256 / 256 b** and `21/21` native assertions passed. |
| **[`Quartic` QNR Control (`k_bench+3`)](maurer_wolf_quartic/cert_jacobi_qnr_shift_control.json)** | `.qmw` on C++17 12T VM | Sealed `SqDH` | `1,339` (`c=3`) | `2,551` | `9,785` | **`13,675`** | **`43.60 s`** (measured) | **Executed live in native C++17 VM:** **256 / 256 b**, `c=0,1,2` rejected as QNR and `c=3` accepted (`21/21` checks). |
| **[Python PH Reference](cheon_colab/full-key-certificate.json)** | Pure Python (`maurer_wolf.py`) | Sealed `SqDH` | `1,286` | *(indep. PH)* | *(2048-blk)* | `1,253,085` | `409.657 s` (measured) | **Certificate verifier rerun:** `valid: true`, exact $[k]G$ target match, shift `0`, **13 stages**. |
| **[Colab Ultra Cheon Benchmark](cheon_colab/cheon_148bit_colab_ultra.ipynb)** | CUDA PTX + OpenMP | Cheon / `389 SqDH` | — | — | — | `389` *(or aux)* | `~2–8 min` *(Colab H100/A100 est.)* | **147.9245 b auxiliary-input partial result**; original `18/18` Python assertions verified. **No local GPU launched.** |
| **[Zero-Oracle Intersection Audit](maurer_wolf_quartic/zero_oracle_intersection.qmw)** | `.qmw` on C++17 VM | **Zero Oracle** | `0` | `0` | `0` | **`0`** | `0.37 s` (measured) | **Executed live in native C++17 VM:** proves $2^{255}$ partition conservation + 20b blind BSGS (`4/4` checks). |

### Independent Verification Summary

- **Native `Quartic` (`.qmw`) VM (`quartic_vm.cpp`):** compiled natively with `clang++ -O3 -std=c++17 -march=native` and executed both `maurer_wolf_256.qmw` (**`66/66` native assertions passed** across the `5,889-SqDH` low-query point, `34.31 s` fast point, and `43.60 s` `k_bench + 3` QNR control) and `zero_oracle_intersection.qmw` (**`4/4` native assertions passed** with `0` oracle calls).
- **Pure-Python full-key certificate:** independently verified via `verify_maurer_wolf.py` (`"valid": true`, `"key_matches_target": true`, **1,253,085 `SqDH` queries**, **409.657 s**, shift **0**, **13 stages**), agreeing on the exact same witness `(u_mod_d1, v_mod_d2 = 1257)` as the `Quartic` `.qmw` solver.
- **Regression checks:** all **13 `unittest` tests** passed across `test_cheon_recovery.py` and `test_maurer_wolf.py`; `verify_cheon_148bit.py --reference` passed **18/18 assertions**.
- **Colab GPU:** notebook is packaged for Colab Ultra (`H100`/`A100`); no local GPU run was launched here.

The independently checked Python target point is:

```text
x = 0x171fb11d89b24290d23958aed9a3bdb22a81a7e33c378f50d8055cdb24d6a20f
y = 0x3e5487b26143351f10dfe2d4363257769716694d331a049df2b91696c823538e
```

<details>
<summary><b>Expand Full 9-Stage Breakdown of the <code>5,889-Query</code> <code>SqDH</code> Reduction Benchmark (<code>cert_ultra_low_sqdh_record.json</code>)</b></summary>

<br/>

Auxiliary Weber-8 CM curve ($-D = -525{,}027{,}343$) over $\mathbb{F}_n$: $E_M(\mathbb{F}_n) \cong E_J(\mathbb{F}_n) \cong \mathbb{Z}_{d_1} \times \mathbb{Z}_{2384}$ ($2384 = 16 \cdot 149$).
Overhead: **`337 SqDH`** (1-shot $\mu_{64}$ Tonelli–Shanks + 3-`SqDH` zero-inversion map) + **`2,551 SqDH`** (Generalized Signed-Offset Shamir JSF Spine) + **`3,001 SqDH`** (7-`SqDH`/step Projective BSGS) = **`5,889 SqDH`** (`212.8×` below the unoptimized Python PH baseline and **`62 SqDH` below** the paper's `5,951`-query Table 3 schedule).

| Stage $s$ | Modulus $M_s$ (Factorization) | Rank-2 $r_2$ | Giant Steps $g_s$ | Stage `SqDH` | Baby Ops Evaluated | Time (s) | Recovered $u_{\text{crt}} \bmod M_s$ | $v_s$ |
|---:|---|---:|---:|---:|---:|---:|---:|---:|
| **8** | `33,530,554,423` (prime) | `1` | `20` | `476` | `620,692,224` | `321.01` | `19,441,427,159` | — |
| **7** | `736,507` (`149 · 4,943`) | `149` | `1` | `341` | `47,519,167` | `27.45` | `416,224` | `65` |
| **6** | `9,118,192` (`16 · 569,887`) | `16` | `1` | `341` *(0-SqDH guard!)* | `71,684,746` | `40.14` | `5,208,785` | `9` |
| **5** | `286,401,769` (`41 · 6,985,409`) | `1` | `2` | `349` | `47,801,984` | `24.29` | `102,575,391` | — |
| **4** | `7,530,239` (prime) | `1` | `1` | `341` | `1,851,776` | `1.09` | `4,832,389` | — |
| **3** | `151,277,087` (`13 · 11,636,699`) | `1` | `1` | `341` | `75,369,216` | `44.15` | `102,512,857` | — |
| **2** | `2,592,784,379` (prime) | `1` | `6` | `378` | `109,947,776` | `58.53` | `1,728,024,114` | — |
| **1** | `17,149,149,799` (prime) | `1` | `14` | `434` | `590,461,190` | `344.09` | `15,587,451,796` | — |
| **0** | `14,868,929` *(direct root)* | `1` | `0` | **`0`** | `3,837,696` | `3.17` | `2,704,392` | — |
| **Total** | **$\prod M_s = d_1$ (244.82 bits)** | **`2,384`** | **`46`** | **`3,001`** | **`1,569,165,775`** | **`864.96`** | **`u_crt = 11905741...6226577`** | **`v_crt = 1257`** |

</details>

---

## Certificate Visualization

[`visualization/`](visualization/) is a local **JSON Crack-style exact-big-integer explorer** for the full-key recovery certificate. It keeps large values exact rather than lossily coercing them to JavaScript numbers and turns the certificate into a navigable, inspectable graph.

| Capability | What It Provides |
|---|---|
| **Expandable certificate graph** | Progressive expansion of nested certificate data with an expandable graph layout. |
| **Search with ancestor expansion** | Finds matching nodes and expands their ancestor chain so results are visible in context. |
| **Pan, zoom & fit** | Desktop and mobile graph navigation with fit-to-view controls. |
| **Node inspector & stage metrics** | Exact values, node details, and per-stage recovery metrics alongside the graph. |
| **Raw JSON workflow** | Inspect raw JSON and import, copy, or download certificate data locally. |

Run the explorer from the repository root:

```bash
cd visualization
npm install
npm run dev
```

Production and quality checks:

```bash
npm run build
npm run lint
```

**Local validation status:** production build, lint, and desktop/mobile interaction checks passed. After dependency updates, `npm audit` reported **zero vulnerabilities**. This directory contains local source code; no hosted deployment is implied.

---

## Google Colab Ultra GPU Suite (`cheon_colab/`)

[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/HarleyCoops/secp256k1Crack/blob/main/cheon_colab/cheon_148bit_colab_ultra.ipynb)

[`cheon_colab/cheon_148bit_colab_ultra.ipynb`](cheon_colab/cheon_148bit_colab_ultra.ipynb) is a **100% self-contained turnkey notebook** (embedding its CUDA C++17 kernel, sealed oracle, and 18-assertion verifier directly in notebook cells) built to replicate and accelerate the paper's **147.92-bit auxiliary-input Cheon partial-recovery benchmark** on **Colab Ultra (`H100 80GB`, `A100 80GB`, or `L4 24GB` + multi-core Xeon/EPYC CPUs)**.

### How to Run on Colab Ultra
1. Click **Open in Colab** above (or upload [`cheon_colab/cheon_148bit_colab_ultra.ipynb`](cheon_colab/cheon_148bit_colab_ultra.ipynb)).
2. Select **`Runtime → Change runtime type → H100 GPU` (or `A100 GPU`) + `High-RAM`**.
3. Click **`Runtime → Run all`**.

### Heterogeneous GPU + CPU Engine Architecture ([`cheon_engine.cu`](cheon_colab/cheon_engine.cu))
- **Pure-32-Bit PTX Comba Arithmetic:** Exploits inline PTX `mad.lo.cc.u32` / `madc.hi.cc.u32` carry chains and `secp256k1` Solinas reduction ($2^{256} \equiv 2^{32} + 977 \pmod p$) with zero local-memory register spills.
- **L2-Pinned `33.08 MiB` Dual $k = 16$ GLV Comb:** Pins the signed-digit comb tables inside H100's `50 MB` / A100's `40 MB` L2 cache via `cudaAccessPropertyPersisting`.
- **Warp-Batched Montgomery Inversion + Cross-Device DP Table:** Double-buffered CUDA streams and concurrent OpenMP CPU worker threads feed canonical $\mu_6$-quotient distinguished points $\bar{x} = \min(x, \beta x, -(x + \beta x))$ into a unified lock-free 64-bit CAS table until a live cross-base (`GPU <-> GPU` or `GPU <-> CPU`) collision solves $6 \cdot q_{67}$ (`69.83`-bit subgroup), combining via CRT with $S$ and $q_{57}$ for **`147.9245` bits** of $\operatorname{ind}_7(k) \bmod (n - 1)$.
- **Companion Verification & CLI Tools:**
  - [`cheon_recovery.py`](cheon_colab/cheon_recovery.py) & [`test_cheon_recovery.py`](cheon_colab/test_cheon_recovery.py) — Standalone transcript replay, toy exhaustive checks, and published residue verification (`paper-verification.json`).
  - [`maurer_wolf.py`](cheon_colab/maurer_wolf.py) & [`verify_maurer_wolf.py`](cheon_colab/verify_maurer_wolf.py) — Strongly-unified 7-coordinate Bernstein–Lange Python Maurer–Wolf baseline (`full-key-certificate.json`).
  - [`verify_sqdh_2_5_ledger.py`](cheon_colab/verify_sqdh_2_5_ledger.py) — Pure-Python numerical auditor for the conditional $q^{2/5}$ Semaev ledger.

---

## The `Quartic` (`.qmw`) Language & Zero-Python VM

To execute the full 256-bit `0M + 8S` Jacobi-quartic Maurer–Wolf solver with **zero Python** and **provable black-box `SqDH` isolation**, [`maurer_wolf_quartic/`](maurer_wolf_quartic/README.md) introduces **`Quartic` (`.qmw`)**—a custom algebraic cryptanalysis language powered by a standalone 2,400-line C++17 compiler and multi-threaded VM ([`quartic_vm.cpp`](maurer_wolf_quartic/quartic_vm.cpp)).

### Capability-Enforced Type System
| `Quartic` Type | Backing Representation | Capabilities & Vault Enforcement |
|---|---|---|
| `Int` | 256-bit signed integer | Exact big-integer math (`+`, `-`, `*`, `/`, `%`, `bit_len`, `bit_at`, `mulmod`, `modinv`) for Garner CRT |
| `Fn` | $\mathbb{F}_n$ (`mod secp256k1` $n$) | Prime-field arithmetic (`+`, `-`, `*`, `/`, `fn_pow`, `fn_inv`) |
| `SecpPt` | Affine `secp256k1` point | Curve group ops (`+`, `-`, `Fn * SecpPt`, `secp_mul_G`, `==`, `secp_is_inf`) |
| `JacobiPub` | Extended $E_J(\mathbb{F}_n)$ point | Public $(X:Y:Z:XX:ZZ)$ curve ops, `jacobi_from_mont`, `jacobi_to_mont_u` |
| `Oracle` | `SealedOracleVault` ID | `oracle_new(seed, shift)`, `oracle_target_cipher(box)`, `oracle_queries(box)` |
| `CipherPt` | Sealed slot token $[a]G$ | **Opaque capability:** permits `A + B`, `A - B`, `-A`, `Fn * A` (`0 SqDH`), `sqdh(box, A)` (`+1 SqDH`), and `reveal(box, A) -> SecpPt`. **No cast or scalar getter exists in the VM.** |

### Example `.qmw` Kernel (`0M + 8S = 8 SqDH` Extended Jacobi Doubling)
```rust
// Equation (6) in pure Quartic (.qmw): 0M + 8S = 8 SqDH calls on sealed CipherPt wires!
fn jdbl_0m8s(box, P) {
    let A_J_loc = Fn(109342274534023592202028039522451939802931332059077205653446175762568611598430);
    let inv2 = Fn(1) / Fn(2);
    let two_div_aJ = Fn(2) / A_J_loc;

    let X1 = P[0]; let Y1 = P[1]; let Z1 = P[2]; let XX1 = P[3]; let ZZ1 = P[4];
    let B   = sqdh(box, Y1);                                      // [1]
    let B2  = sqdh(box, B);                                       // [2]
    let U   = sqdh(box, XX1);                                     // [3]
    let V   = sqdh(box, ZZ1);                                     // [4]
    let Z3  = V - U;
    let ZZ3 = sqdh(box, Z3);                                      // [5]
    let T   = (sqdh(box, X1 + Z1) - XX1) - ZZ1;                   // [6]
    let T2  = two_div_aJ * ((B - U) - V);                         // [0 SqDH: public Fn scale!]
    let X3  = inv2 * ((sqdh(box, T + Y1) - T2) - B);              // [7]
    let XX3 = sqdh(box, X3);                                      // [8]
    let Y3  = (Fn(2) * B2 - A_J_loc * XX3) - ZZ3;                 // [0 SqDH!]
    return [X3, Y3, Z3, XX3, ZZ3];
}
```

### Build & Run `.qmw` Programs Locally
```bash
cd maurer_wolf_quartic
clang++ -O3 -std=c++17 -march=native quartic_vm.cpp -o quartic_vm

# 1. Run all 3 full 256-bit SqDH-reduction benchmarks (Fast 34s, QNR k+3 Control, and 5,889-SqDH Low-Query) + 66/66 assertions:
./quartic_vm maurer_wolf_256.qmw

# 2. Run the zero-oracle Cheon x Maurer-Wolf candidate-intersection audit (0 SqDH, 4/4 assertions):
./quartic_vm zero_oracle_intersection.qmw
```

---

## Security Boundary Audit: Can We Unlock Arbitrary `secp256k1` Keys?

[`sqdh-list-research/`](sqdh-list-research/README.md) (39 Lean 4 proof files + 20 audit notes) and [`zero_oracle_intersection.qmw`](maurer_wolf_quartic/zero_oracle_intersection.qmw) formalize every barrier standing between oracle-assisted recovery and standalone public keys $P = [k]G$:

1. **Why Unassisted Candidate Intersection Doesn't Shrink Below $2^{255}$ ([`zero_oracle_intersection.qmw`](maurer_wolf_quartic/zero_oracle_intersection.qmw)):**
   - Without $[k^d]G$, Cheon's multiplicative cosets partition all $n - 1 \approx 2^{256}$ scalars (`0` keys eliminated; $\Pr[k \in H_S] = 1.56 \times 10^{-70}$).
   - Without `SqDH`, Maurer–Wolf's smooth curve $E_M(\mathbb{F}_n)$ covers all quadratic-residue $u$-lifts ($(M + 2)/2 \approx 2^{255}$ keys = **50% of the keyspace**), and its 9 stage moduli remain multiplied ($\prod M_s \approx 2^{256}$) rather than summed.
2. **Why $q^{2/5+o(1)} \approx 2^{102.4}$ Is Conditional ([`SqDHSecp256k1Ledger.lean`](sqdh-list-research/lean/SqDHSecp256k1Ledger.lean), [`SqDHAsymmetricCost.lean`](sqdh-list-research/lean/SqDHAsymmetricCost.lean)):**
   - Using two large factor-base slots ($B \approx q^{2/5}$) and one small slot ($L \approx q^{1/5}$), short bipartite cycles cancel both $B$-blocks and reduce relation solving to $\widetilde{O}(L^2) \approx 2^{102.4}$ ops (`2^{113.02}` calls concretely)—**if and only if** each 3-point Semaev summation-polynomial query $S_3(x_1, x_2, x_3, x_T) \equiv 0 \pmod p$ runs in cost $T = q^\theta$ with **$\theta < 1/8$** (**$< 2^{14}\text{--}2^{21}$ EC ops/call** concretely).
   - Both proposed $q^{o(1)}$ contractors are **galactic** at 256 bits: Kaarelson's `fast-ecdlp` ([`concrete-engine-cost-audit.md`](sqdh-list-research/notes/concrete-engine-cost-audit.md)) routes 256-bit queries into a lookup tree of **$2^{9.96 \times 10^{28}}$ leaves**, while Bochum's Boolean tensor network ([`bochum-subexponential-audit.md`](sqdh-list-research/notes/bochum-subexponential-audit.md)) crosses over past $\log_2 b \approx 10^{15}$.
3. **Why Spectral Shortcuts Vanish (Paper Section 5):**
   - Full `18,051,648`-point multiplicative FFTs on $H_S / \mu_6$ follow exact $\mathrm{Exp}(1)$ white noise (spectral flatness `0.5615` vs. $e^{-\gamma} = 0.56146$).
4. **Why Coordinate Squaring ($\bmod\ p$), ECDH, and Divisor Pairings Do Not Leak `SqDH`:**
   - Elliptic-curve point operations square base-field coordinates modulo $p \neq n$ (yielding $[2a]G$, not $[a^2 \bmod n]G$; the polynomial map $x([a]G) \mapsto x([a^2]G)$ has maximal degree $(n - 3)/2 \approx 2^{255}$ by Theorem `thm:obstr`).
   - Standard ECDH hashes shared points (`SHA-256(x([k]Q))`) in RAM and is strictly degree-1 linear in $Q$.
   - Weil/Tate divisor pairings (MOV reduction) require extension degree $m = (n - 1)/6 \approx 2^{253.4}$ on `secp256k1`, making divisor evaluation infeasible.

---

## Future Ideas & Development Roadmap

### A. Systems, GPU & `Quartic` Compiler Engineering
1. **Colab Ultra CUDA Backend for `Quartic` (`maurer_wolf_256_colab_ultra.ipynb` — Target `< 1.5 s` Low-Query Run):**
   - Offload `quartic_vm.cpp`'s `parallel_bsgs_jacobi` (`1.57B` baby ops in the `5,889-SqDH` schedule) onto H100/A100 GPUs by pairing our `33.08 MiB` L2-persisting CUDA GLV comb with 3-mul affine Jacobi baby steps over $\mathbb{F}_n$, compressing the `865 s` CPU run into **`~1–2 seconds`**.
2. **Sub-`5,750 SqDH` 3-Way Shamir & Shortest-Addition-Chain Pass in `.qmw`:**
   - Extend `jmul_wnaf4`'s signed-offset 2-split JSF (`2,551 SqDH`) to 3-way multi-scalar JSF ($k = \alpha 2^{2h} + \beta 2^h + \gamma$) and exact Bergeron–Berstel–Brlek–Duboc addition chains for the 8 spine moduli, targeting **`< 2,380 SqDH`** on the spine (**`< 5,720 SqDH`** end-to-end).
3. **GPU Cycle-Free $\mu_6$ GLV-Rho Notebook (Algorithm 3):**
   - Implement the paper's zero-overhead BLS canonical-$P_{\min}$ 16-tag ring-buffer escape inside `cheon_engine.cu` to benchmark 100% short-cycle elimination at `0.00%` extra EC ops on `48–64`-bit scaled `secp256k1` challenges on Colab Ultra.

### B. Cryptanalytic & Formal-Verification Frontiers
4. **Empirical Prime-Field Semaev $S_3$ / Gröbner / Tensor Scaling Harness ($p \in [2^{16}, 2^{48}]$):**
   - Build a reproducible `.qmw` + SAT/Gröbner/TN testbed on scaled prime-order $j = 0$ curves to measure concrete treewidth, degree of regularity, and the split-radix coefficient functional $c_B(P) = x([a^2]G)^B$ proposed in [`open-directions.md`](sqdh-list-research/notes/open-directions.md) against the $\theta = 1/8$ break-even line.
5. **Lean 4 Formalization of the Néron–Severi $m^4 \le 72 \alpha D n^3$ Correspondence Bound:**
   - Machine-check the intersection-theory proof sketch in [`open-directions.md`](sqdh-list-research/notes/open-directions.md) on $E \times E$ inside `sqdh-list-research/lean/`, establishing unconditional projection-degree lower bounds for any fixed algebraic curve approximating $([a]G, [a^2]G)$.
6. **Multi-Curve Smoothness Atlas (`BN254`, `BLS12-381`, `Ed25519`):**
   - Extend the Weber-8 CM Cornacchia search ($-D \equiv 7 \pmod 8$) and `.qmw` solver templates to `BN254` (see [`SqDHBN254Parameters.lean`](sqdh-list-research/lean/SqDHBN254Parameters.lean)), `BLS12-381`, and `Curve25519` to compare concrete `SqDH` query floors across SNARK and EdDSA curves.

---

## Progress in This Session

| Area | Verified State |
|---|---|
| **Native `Quartic` `.qmw` commits** | [`93cf6f6`](https://github.com/HarleyCoops/secp256k1Crack/commit/93cf6f6) & [`8c37a65`](https://github.com/HarleyCoops/secp256k1Crack/commit/8c37a65) — C++17 `Quartic` VM, `5,889-SqDH` 256-bit solver (`66/66` checks), and zero-oracle intersection audit (`4/4` checks). |
| **Remote Python solver commit** | [`11665fb95afe7cc28bbbe59f9c1be1754079209e`](https://github.com/HarleyCoops/secp256k1Crack/commit/11665fb95afe7cc28bbbe59f9c1be1754079209e) — full 256-bit implicit Python Maurer–Wolf baseline (`1,253,085 SqDH`). |
| **Remote explorer commit** | [`cf7ab3d051363c1a47ea34946f398cfbce9400e5`](https://github.com/HarleyCoops/secp256k1Crack/commit/cf7ab3d051363c1a47ea34946f398cfbce9400e5) — interactive big-integer recovery certificate explorer (`visualization/`). |
| **Explicit non-claims** | No GPU was launched, no Hugging Face table was published, and no $q^{108}$-wall or standalone-key breakthrough is claimed. |

---

## Repository Directory Map

```text
secp256k1Crack/
├── maurer_wolf_quartic/                  # Zero-Python Quartic (.qmw) language & 5,889-SqDH 256-bit solver
│   ├── quartic_vm.cpp                    # Standalone C++17 lexer, parser, capability VM & 128-lane GLV comb
│   ├── maurer_wolf_256.qmw               # 9-stage 0M+8S Jacobi-quartic solver + 66/66 native assertions
│   ├── zero_oracle_intersection.qmw      # Zero-oracle Cheon x Maurer-Wolf intersection & blind BSGS audit
│   ├── cert_ultra_low_sqdh_record.json   # Native 5,889-SqDH low-query reduction certificate
│   ├── cert_jacobi_fast.json             # Native 34.31 s fast-mode reduction certificate
│   └── cert_jacobi_qnr_shift_control.json# Native k_bench+3 QNR-shift (c=0,1,2 -> c=3) certificate
├── cheon_colab/                          # Google Colab Ultra CUDA + OpenMP Cheon & Python baselines
│   ├── cheon_148bit_colab_ultra.ipynb    # Self-contained H100/A100 Colab Ultra 147.92-bit Cheon notebook
│   ├── cheon_engine.cu                   # 32-bit PTX Comba CUDA + OpenMP distinguished-point engine
│   ├── sealed_sqdh_oracle.py             # Closure-sealed SqDH vault + free addition-chain base twisting
│   ├── cheon_recovery.py                 # Standalone Cheon DP solver, replay & paper residue verifier
│   ├── maurer_wolf.py                    # 7-coord strongly-unified Python Maurer-Wolf PH baseline (1.25M SqDH)
│   ├── verify_cheon_148bit.py            # 18/18 pure-Python Cheon assertion suite
│   ├── verify_maurer_wolf.py             # Certificate verifier for full-key-certificate.json
│   └── verify_sqdh_2_5_ledger.py         # Concrete cost auditor for q^(2/5) Semaev decomposition
├── sqdh-list-research/                   # Formal Lean 4 proofs & contractor audits for q^(2/5+o(1)) SqDH
│   ├── lean/                             # 39 Lean 4 modules (SqDHSecp256k1Ledger, SqDHAsymmetricCost, ...)
│   ├── notes/                            # 20 technical audits (Bochum TN, fast-ecdlp, open-directions, ...)
│   └── validation/                       # Reproducible JSON verification certificates
├── visualization/                        # Local exact-big-integer JSON certificate explorer
│   ├── src/App.tsx                       # Expandable graph, search, inspector, stage metrics & JSON tools
│   ├── src/data/full-key-certificate.json# Bundled full-key recovery certificate
│   └── package.json                      # Vite development, production build & lint commands
├── main.tex & appendix.tex               # Full 19-page LaTeX paper source (`latexmk -pdf main.tex`)
├── figures/                              # Vector PDF plots (Figures 1–4)
└── original/paper1.pdf                   # Reference PDF
```
