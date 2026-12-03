# crypto

Code, proofs, custom `Quartic` (`.qmw`) cryptanalysis language, and recovered LaTeX source for:

> **From $2^{54.37}$ Free-Base Cheon to 5,951-Query Jacobi-Quartic Maurer–Wolf: Concrete
> Auxiliary-Input Cryptanalysis, Spectral Structure, and Cycle-Free GLV-Rho on `secp256k1`**
> — Cassandra A. Heart (Quilibrium, Inc.)

---

## Repository Layout

| Path | Contents |
|---|---|
| `maurer_wolf_quartic/` | **Zero-Python `Quartic` (`.qmw`) language & C++17 multi-threaded VM** (`quartic_vm.cpp`) + full 256-bit `0M + 8S` Jacobi-quartic Maurer–Wolf solver (`maurer_wolf_256.qmw`) achieving **`5,889 SqDH` queries** (`212.8×` below the unoptimized Python PH baseline and `-62` below the paper's `5,951` record), `34.31 s` Fast crack, `k+3` QNR-shift control, and `66/66` native assertions |
| `cheon_colab/` | Heterogeneous CUDA GPU + OpenMP CPU Colab Ultra replication of the live **147.92-bit Cheon crack** (`cheon_148bit_colab_ultra.ipynb`, `cheon_engine.cu`, `18/18` assertions), correctness-first Python Maurer–Wolf baseline (`maurer_wolf.py`, `1,253,085 SqDH`), and `verify_sqdh_2_5_ledger.py` |
| `sqdh-list-research/` | Lean 4 proofs & notes for the conditional $q^{2/5+o(1)}$ ($2^{102.4}$ asymptotic scale) asymmetric bipartite-cycle $\mathsf{SqDH}$ reduction and galactic contractor audits |
| `main.tex`, `appendix.tex` | Full paper text, Sections 1–7, Tables 1–5, Proofs (App. A), Certified Curve Parameters (App. B), Algorithms 1–3 (App. C) |
| `figures/*.pdf`, `original/paper1.pdf` | Vector-cropped Figures 1–4 and original PDF |

---

## The `Quartic` (`.qmw`) Language: How `.qmw` Files Work and Run

`Quartic` (`.qmw` = *Quartic Maurer–Wolf*) is a domain-specific, capability-safe algebraic cryptanalysis language implemented in pure C++17 (`maurer_wolf_quartic/quartic_vm.cpp`, zero external libraries, zero Python).

### 1. Execution Pipeline
1. **Lexer & Recursive-Descent AST Parser:** Tokenizes `.qmw` source into `fn` declarations, lexical `let` bindings, `if`/`else`, `while`, `for i in a..b` ranges, arrays, JSON-serializable maps, overloaded algebraic operators, and `assert(cond, msg)` proof gates.
2. **Startup Table Synthesis (~120 ms):** Before executing top-level statements, the VM builds an L3-resident **`16.54 MiB` $k = 16$ signed GLV comb table** for `secp256k1`'s generator $G$ (`271,024` compact affine points in pure 32-bit limbs) using batched Montgomery inversions.
3. **Capability-Tagged Tree-Walking VM + Hardware Intrinsics:** High-level protocol math (Tonelli–Shanks lifting, birational maps, `0M + 8S` Jacobi-quartic chains, polarization, Garner CRT) executes directly in `.qmw` over sealed handles, while embarrassingly parallel baby-step sweeps dispatch to multi-threaded C++17 `std::thread` intrinsics (`bsgs_jacobi_search`, `direct_root_stage0`) running 128-lane Montgomery batch inversions.

### 2. First-Class Algebraic & Capability Types

| `Quartic` Type | Representation | Permitted Operations & Security Boundary |
|---|---|---|
| `Int` | 256-bit signed integer | Exact big-integer arithmetic (`+`, `-`, `*`, `/`, `%`, `bit_len`, `bit_at`, `mulmod`, `modinv`) for lossless 256-bit Garner CRT |
| `Fn` | $\mathbb{F}_n$ (`mod secp256k1` order $n$) | Full field arithmetic (`+`, `-`, `*`, `/` via Fermat/Solinas reduction, `fn_pow`, `fn_inv`) |
| `SecpPt` | Affine `secp256k1` point over $\mathbb{F}_p$ | Curve group law (`+`, `-`, `Fn * SecpPt`, `secp_mul_G`, `==`, `secp_is_inf`) |
| `JacobiPub` | Extended $(X:Y:Z:XX:ZZ)$ on $E_J(\mathbb{F}_n)$ | Public auxiliary-curve arithmetic (`0M + 8S` doubling, `19S` addition, scalar mul, `jacobi_to_mont_u`) |
| `Oracle` | Handle to `SealedOracleVault` | `oracle_new(seed, offset)`, `oracle_target_cipher(box)`, `oracle_queries(box)` |
| `CipherPt` | Opaque token $[x]G$ inside vault | **Capability-sealed:** supports homomorphic `A + B`, `A - B`, `-A`, `Fn * A`, `sqdh(box, A)` (`+1` query), and `reveal(box, A) -> SecpPt`. **Cannot** be cast, printed, or inspected as `Fn` or `Int`. |

Because `CipherPt` holds only an integer index into `SealedOracleVault::hidden_scalars_` (a `private` C++ vector with no getter), `.qmw` code is **type-theoretically incapable of cheating**: the only nonlinear operation on hidden scalars is `sqdh(box, A)`, and every call increments an immutable query counter.

### 3. Build & Run `.qmw` Programs (Zero Python)

```bash
cd maurer_wolf_quartic
clang++ -O3 -std=c++17 -march=native quartic_vm.cpp -o quartic_vm

# Execute all 3 live 256-bit cracks + 66/66 native cryptographic assertions:
./quartic_vm maurer_wolf_256.qmw
```

---

## Key Recovery on `secp256k1`: Regimes, Live Findings, and Reproduction

Whether and how a `secp256k1` private key $k \in [1, n-1]$ can be recovered from $P = [k]G$ depends strictly on **what auxiliary access is available**:

### Regime 1: Full 256-Bit Key Recovery with a `SqDH` Oracle (`5,889` Queries Live)
Given a black-box **Square Diffie–Hellman (`SqDH`) oracle** ($\mathsf{SqDH}([a]G) = [a^2 \bmod n]G$), `maurer_wolf_quartic/maurer_wolf_256.qmw` recovers **all 256 bits** of $k$ using an auxiliary Weber-8 CM curve ($-D = -525{,}027{,}343$) over $\mathbb{F}_n$ whose group order $M = d_1 \cdot 2384$ splits into 9 smooth stages ($\le 35$ bits):

1. **Autonomous Shift & 1-Shot Implicit Tonelli–Shanks (`334` QNR / `337` QR `SqDH`):** Shifts $[u]G = P + [c]G$ until $[z]G = [u^3 + A_M u^2 + u]G$ is a quadratic residue in $\mathbb{F}_n$ ($n - 1 = 64 \cdot q_{\text{TS}}$ tests QR and extracts $[\sqrt{z}]G$ against 32 public $\mu_{64}$ points at `0` extra `SqDH`), then maps $E_M \to E_J : y^2 = x^4 + 2a_J x^2 + 1$ in `3 SqDH` with zero inversions.
2. **Generalized Signed-Offset Shamir JSF Spine (`2,551 SqDH`):** Builds checkpoints $C_0 \to \dots \to C_8$ using `0M + 8S = 8 SqDH` extended Jacobi-quartic doublings and optimal $k = \alpha \cdot 2^h \pm \beta$ signed-offset Joint Sparse Form chains (`62 SqDH` below the paper's `2,613` spine).
3. **Top-Down 7-`SqDH`/Step Projective BSGS (`3,001 SqDH`):** Solves Stages $8 \to 1$ from top down, absorbing known public CRT partial sums $T_s$ into public anchors at `0 SqDH`, batch-inverting denominators via a `127`-leading-1s chain (`337 SqDH`), and disambiguating Stage 6's 2-torsion $x_J$-fiber via a `0-SqDH` projective wire check.
4. **Zero-Inversion Direct Root Stage 0 (`0 SqDH`):** Sweeps the final 24-bit factor $M_0 = 14{,}868{,}929$ publicly on $E_J(\mathbb{F}_n)$ until $[u_M(T_0 + [\tilde{u}_0]B_0) - c]G = P$.

| Implementation / Operating Point | `Lift+Map` | `Spine` | `Inv+BSGS` | **Total `SqDH`** | Wall Time | Recovered 256-Bit Secret |
|---|---:|---:|---:|---:|---:|---|
| Python Independent PH Baseline (`cheon_colab/maurer_wolf.py`) | `1,286` | *(indep. PH)* | *(unbatched)* | `1,253,085` | `409.66 s` | `0x7776a546...e20e6dda` |
| **`Quartic` `.qmw` Fast Mode** (`cert_jacobi_fast.json`) | `337` | `2,551` | `9,785` | **`12,673`** | **`34.31 s`** | `0x7776a546...e20e6dda` |
| **`Quartic` `.qmw` QNR Control `k+3`** (`cert_jacobi_qnr_shift_control.json`) | `1,339` (`c=0,1,2` QNR $\to$ `c=3`) | `2,551` | `9,785` | **`13,675`** | **`43.60 s`** | `0x7776a546...e20e6ddd` |
| **`Quartic` `.qmw` Ultra-Low Record** (`cert_ultra_low_sqdh_record.json`) | `337` | **`2,551`** | **`3,001`** | **`5,889`** (`212.8×` < Python; `-62` < paper) | `864.96 s` | `0x7776a546...e20e6dda` |

### Regime 2: 147.92-Bit Partial Key Recovery with Cheon Auxiliary Inputs (`cheon_colab/`)
Given strong-DH / powers-of-tau points $\{[k^d]G\}$ (or `389` `SqDH` chain queries), `cheon_colab/cheon_148bit_colab_ultra.ipynb` recovers $\operatorname{ind}_7(k) \bmod (6 \cdot S_{\text{comb}} \cdot q_{57} \cdot q_{67})$ (**`147.9245` of 256 bits**) via single-table $K$-base free addition-chain rho and heterogeneous CUDA 32-bit Comba + OpenMP CPU distinguished-point search (`~2^{35.5}` steps). Because $n - 1$'s remaining 108-bit cofactor $q_{108}$ is prime, Cheon-1 stops at 147.92 bits unless $q_{108}$-power auxiliary inputs are also exposed.

### Regime 3: Standalone Public Key $P = [k]G$ — Why Arbitrary Keys Remain Locked ($2^{127.03}$)
First, note that **`G` is already public** (`G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798, 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)`). What protects any real-world `secp256k1` key $P = [k]G$ is that **real protocols (Bitcoin, Ethereum, ECDSA, ECDH) expose neither a `SqDH` oracle nor $[k^d]G$ power points**.

To bridge Maurer–Wolf (`5,889 SqDH` calls) to a standalone key $P = [k]G$ without an oracle, one would have to **instantiate `SqDH` (or solve ECDLP directly) via algebraic point decomposition**:

- **The Conditional $q^{2/5+o(1)} \approx 2^{102.4}$ Reduction (`sqdh-list-research/`):** At arity $m = 3$ with two hashed factor-base slots ($B \approx q^{2/5}$) and one small slot ($L \approx q^{1/5}$), short bipartite cycles cancel both $B$-blocks and leave $2L + 1 \approx 2^{51}$ sparse linear equations solvable in $\widetilde{O}(L^2) \approx 2^{102.4}$ field ops (`2^{113.02}` decomposition calls in [`SqDHSecp256k1Ledger.lean`](sqdh-list-research/lean/SqDHSecp256k1Ledger.lean)).
- **The Missing Piece (Sub-$2^{21}$ Point-Decomposition Contractor):** Each relation requires solving $X_1 + X_2 + X_3 = T$ with $X_i \in F_i \subset E(\mathbb{F}_p)$ via Semaev's 3rd summation polynomial $S_3(x_1, x_2, x_3, x_T) = 0$. By [`SqDHAsymmetricCost.lean`](sqdh-list-research/lean/SqDHAsymmetricCost.lean), total work is $q^{2(1 + 2\theta)/5}$, beating unassisted GLV-rho ($2^{127.03}$) **only if** a single 3-point decomposition runs in $\theta < 1/8$ (**$< 2^{14}$–$2^{21}$ EC ops/call** concretely).
- **Why Both Known $q^{o(1)}$ Contractors Fail at 256 Bits:**
  1. *Kaarelson `fast-ecdlp`* ([`concrete-engine-cost-audit.md`](sqdh-list-research/notes/concrete-engine-cost-audit.md)): routes 256-bit inputs into a precomputed tree of **$2^{9.96 \times 10^{28}}$ leaves**; its table-free `v2` mode crosses over only past $\log_2(\log_2 p) \ge 4.37 \times 10^7$.
  2. *Bochum Boolean Tensor Network* ([`bochum-subexponential-audit.md`](sqdh-list-research/notes/bochum-subexponential-audit.md)): leaves `ContractionSolver` as an uninstantiated axiom; Boolean TN treewidth over $\mathbb{F}_p$ only beats Pollard's $\rho$ past $\log_2 b \approx 10^{15}$.
- **No Spectral Shortcut (Section 5):** Full `18,051,648`-point multiplicative FFTs over $H_S / \mu_6$ match exact $\mathrm{Exp}(1)$ white noise (`0.5615` vs $e^{-\gamma} = 0.56146$), ruling out Fourier leakage.

**Bottom line:** Without a breakthrough sub-$2^{21}$-op prime-field Semaev $S_3$ contractor (which would still leave $\ge 2^{102.4}$–$2^{113}$ classical work) or a fault-tolerant quantum computer running Shor's algorithm (~`2,330` logical qubits), standalone `secp256k1` keys remain at **$2^{127.03}$ classical group operations** (cycle-free $\mu_6$ GLV-rho).

---

## Paper Build

```bash
latexmk -pdf main.tex
```

Works on Overleaf with default TeX Live (`pdfLaTeX`, 19 pages, A4).
