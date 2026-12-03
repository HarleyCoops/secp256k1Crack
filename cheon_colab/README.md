# Live 147.92-Bit Cheon Crack on `secp256k1` — Colab Ultra CUDA + OpenMP Engine

[![Open In Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/HarleyCoops/secp256k1Crack/blob/main/cheon_colab/cheon_148bit_colab_ultra.ipynb)

Replication of **Contribution #2 (Section 3 & Table 2)** of *"From $2^{54.37}$ Free-Base Cheon to 5,951-Query Jacobi-Quartic Maurer–Wolf"* (Cassandra A. Heart, Quilibrium, Inc.) engineered for **Google Colab Ultra GPUs (`H100 80GB`, `A100 80GB`, `L4 24GB`) + Multi-Core Xeon/EPYC Host CPUs**.

## Quick Start on Google Colab Ultra

1. Open [`cheon_148bit_colab_ultra.ipynb`](./cheon_148bit_colab_ultra.ipynb) directly in Google Colab (via the badge above or `File -> Upload notebook`).
2. Select **`Runtime -> Change runtime type -> H100 GPU` (or `A100 GPU`) + `High-RAM`**.
3. Click **`Runtime -> Run all`**.

> `cheon_148bit_colab_ultra.ipynb` is **100% self-contained**: it embeds `cheon_engine.cu`, `sealed_sqdh_oracle.py`, and `verify_cheon_148bit.py` directly inside the notebook cells so it runs cleanly even without cloning the repository.

## Architecture Highlights

| Component | Apple M1 Max Paper Baseline | Colab Ultra CUDA + OpenMP Engine |
|---|---|---|
| $\mathbb{F}_p$ Limb Arithmetic | Pure-32-bit Metal `mulhi` Comba + Solinas | Pure-32-bit CUDA `__umulhi` & inline PTX `mad.lo.cc.u32` / `madc.hi.cc.u32` + Solinas |
| Fixed-Base Scalar Mult | $k = 16$ signed GLV comb (`33.1 MB` dual-table in 48 MB SLC) | $k = 16$ signed GLV comb (`33.08 MiB` dual-table pinned via `cudaAccessPropertyPersisting` in H100 50 MB / A100 40 MB L2) |
| Addition Tree | 4-stage batched affine binary tree + $x$-only final add | Warp-parallel prefix/suffix Montgomery batch inversion (`0` bytes local spill) + 32-walk OpenMP CPU batches |
| Subgroup State | 70-bit `U128` carries ($\text{ord} = 6 \cdot q_{67} \approx 2^{69.83}$) | Shared `__host__ __device__` `U128` verified bit-exact across `256 walks × 8 steps` (`GPU <-> CPU`) |
| Collision Engine | Unified zero-lock open-addressing DP table (`dp_bits = 6, 10`) | Double-buffered multi-stream CUDA + concurrent OpenMP CPU workers into unified lock-free CAS DP table |
| End-to-End Audit | `18/18` zero-dependency pure-Python assertions | `verify_cheon_148bit.py` (`18/18` independent pure-Python assertions) |

## Files

- [`cheon_148bit_colab_ultra.ipynb`](./cheon_148bit_colab_ultra.ipynb) — Turnkey self-contained Colab Ultra notebook.
- [`cheon_engine.cu`](./cheon_engine.cu) — Unified CUDA + OpenMP C++17 solver & microbenchmark engine (also compiles cleanly in pure-CPU C++ mode when `nvcc` is absent).
- [`sealed_sqdh_oracle.py`](./sealed_sqdh_oracle.py) — Closure-sealed black-box $\mathsf{SqDH}$ oracle + 2-branch Pohlig–Hellman addition chain + 0-$\mathsf{SqDH}$ public free-base twisting.
- [`verify_cheon_148bit.py`](./verify_cheon_148bit.py) — Zero-dependency pure-Python verifier (`18/18` cryptographic assertions).
