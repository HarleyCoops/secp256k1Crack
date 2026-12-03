# crypto

LaTeX source recovered from `paper1.pdf`:

> **From 2^54.37 Free-Base Cheon to 5,951-Query Jacobi-Quartic Maurer–Wolf: Concrete
> Auxiliary-Input Cryptanalysis, Spectral Structure, and Cycle-Free GLV-Rho on secp256k1**
> — Cassandra A. Heart (Quilibrium, Inc.)

## Files

| File | Contents |
|---|---|
| `main.tex` | Front matter, Sections 1–7, Tables 1–5, bibliography |
| `appendix.tex` | Appendix A (proofs), B (curve parameters), C (Algorithms 1–3) |
| `figures/*.pdf` | Figures 1–4, cropped as vector PDF from the original |
| `original/paper1.pdf` | The source PDF, for comparison |
| `cheon_colab/` | Heterogeneous CUDA GPU + OpenMP CPU Colab Ultra replication of the live 147.92-bit Cheon crack (`cheon_148bit_colab_ultra.ipynb`, 18/18 pure-Python assertions) + `verify_sqdh_2_5_ledger.py` |
| `sqdh-list-research/` | Lean 4 proofs & notes for the conditional $q^{2/5+o(1)}$ ($2^{102.4}$ asymptotic scale) asymmetric bipartite-cycle $\mathsf{SqDH}$ reduction and galactic contractor audits |
| `maurer_wolf_quartic/` | Custom zero-Python capability-safe language **`Quartic` (`.qmw`)** + native C++17 multi-threaded VM (`quartic_vm.cpp`) executing the full 256-bit `0M + 8S` Jacobi-quartic Maurer–Wolf solver (`5,889 SqDH` record beating `5,951`, `34.3 s` Fast mode, `k+3` QNR-shift control, `66/66` native assertions) |

## Security Audit Note: Does $q^{2/5}$ Mean `secp256k1` Is $2^{102.4}$-Bit Secure?

**Not concretely today — only conditionally / asymptotically ($q^{2/5+o(1)}$).** As documented in [`sqdh-list-research/README.md`](sqdh-list-research/README.md) and verified by `python cheon_colab/verify_sqdh_2_5_ledger.py`:

- **Where $2^{102.4}$ comes from:** At arity $m = 3$, using two large hashed factor-base slots ($B \approx q^{2/5}$) and one small slot ($L \approx q^{1/5}$), short $O(\log N)$ cycles in the $(F_1, F_2)$ bipartite graph cancel both large blocks, leaving $n = 2L + 1 \approx 2^{51}$ sparse equations solved in $\widetilde{O}(L^2) \approx q^{2/5}$ ops (`(2^256)^(2/5) = 2^102.4`; conservative Lean ledger [`SqDHSecp256k1Ledger.lean`](sqdh-list-research/lean/SqDHSecp256k1Ledger.lean) uses $2^{104}$ accepted rows and **$2^{113.02}$ decomposition calls**).
- **Why both existing $q^{o(1)}$ contractors are galactic at 256 bits:**
  1. *Kaarelson `fast-ecdlp`* ([`concrete-engine-cost-audit.md`](sqdh-list-research/notes/concrete-engine-cost-audit.md)): 256-bit queries ($\ell \le 1{,}552$) fall below the guard $T_1(m) \approx 1.42 \times 10^{28}$, routing into a literal precomputed lookup tree of **$2^{9.96 \times 10^{28}}$ leaves**; its non-table `v2` schedule only crosses over past $\log_2(\log_2 p) \ge 4.37 \times 10^7$.
  2. *Bochum Boolean Tensor Network* ([`bochum-subexponential-audit.md`](sqdh-list-research/notes/bochum-subexponential-audit.md)): Its Lean `ContractionSolver` is an abstract oracle without a time bound, and its $2^{O(b/\sqrt{\log b})}$ schedule crosses over Pollard's $\rho$ only around $\log_2 b \approx 10^{15}$ ($s \ge 2^{2^{17}}$ edges).
- **Concrete break-even gate ([`SqDHAsymmetricCost.lean`](sqdh-list-research/lean/SqDHAsymmetricCost.lean)):** With per-call contractor cost $T = q^\theta$, total exponent is $s(\theta) = \frac{2(1 + 2\theta)}{5}$, requiring $\theta < 1/8$ ($T \ll 2^{32}$ ops/call) asymptotically and **$< 2^{14}$–$2^{21}$ EC ops/call** concretely to beat unassisted `secp256k1` GLV-rho ($2^{127.03}$).

## Build

```
latexmk -pdf main.tex
```

Works on Overleaf with the default TeX Live (pdfLaTeX). Output is 19 pages, A4.

## Notes on the recovery

- The original was most likely set with the IACR Transactions class (`iacrtrans`, preprint
  mode). That class is not in TeX Live, so `main.tex` uses `article` with a look-alike
  layout (Latin Modern, sans-serif headings, the same running heads).
- Figures 1–4 were pgfplots in the original. The plot code is not stored in the PDF, so the
  figures are exact vector crops of the original pages, not editable plot source.
- Text, equations, tables, theorems, proofs, algorithms and references were retyped from the
  PDF text layer and checked against page renders.
