# `Quartic` (`.qmw`) — Capability-Safe Cryptanalysis Language & `0M + 8S` Jacobi Maurer–Wolf Solver

Zero-Python custom programming language (`Quartic`, `.qmw`) and native C++17/OpenMP compiler + virtual machine (`quartic_vm`) implementing **Section 4, Appendix B, Table 3, and Algorithm 2** of *"From $2^{54.37}$ Free-Base Cheon to 5,951-Query Jacobi-Quartic Maurer–Wolf"* (Cassandra A. Heart, Quilibrium, Inc.).

## Language Highlights (`Quartic` / `.qmw`)

- **Language-Enforced Black-Box `SqDH` Isolation**: `CipherPt` handles live inside a hardware-sealed `Oracle` vault. `Quartic` permits linear group operations (`A + B`, `A - B`, `-A`, `pub_fn * A`), `sqdh(box, A)` (incrementing an immutable query counter), and `reveal(box, A) -> SecpPt`, while **forbidding any extraction or cast from `CipherPt` to `Fn`/`Int`**.
- **Native 256-Bit Algebraic Primitives**: First-class `Int` (256-bit signed integers for exact Garner CRT), `Fn` ($\mathbb{F}_n$ modulo `secp256k1` order $n$), `SecpPt` (`secp256k1` points), `JacobiPub` ($E_J(\mathbb{F}_n)$ points), arrays, maps, functions, loops, and `assert` proof checks.
- **Multi-Core `std::thread` $k = 16$ GLV Comb Intrinsics**: Parallel baby-step search (`bsgs_jacobi_search` with 3-mul affine baby steps, 128-lane Montgomery batch inversion, and a 0-`SqDH` projective Stage-6 2-torsion verifier) and zero-inversion Stage-0 direct root search (`direct_root_stage0`) backed by a `16.54 MiB` signed-window GLV comb table of `G`.

## Live Full 256-Bit `SqDH` Reduction Benchmarks (`maurer_wolf_256.qmw`, Zero Python, `66/66` Native Assertions)

| Operating Point | Certificate | `Lift+Map` | `Adaptive Spine` | `Inv+BSGS` | **Total `SqDH`** | Wall Time | Recovered 256-Bit Key |
|---|---|---:|---:|---:|---:|---:|---|
| **Fast Mode** | `cert_jacobi_fast.json` | `337` | `2,551` | `9,785` | **`12,673`** | `34.31 s` | `0x7776a546...e20e6dda` |
| **QNR Control (`k+3`)** | `cert_jacobi_qnr_shift_control.json` | `1,339` (`c=0,1,2` QNR -> `c=3`) | `2,551` | `9,785` | **`13,675`** | `43.60 s` | `0x7776a546...e20e6ddd` |
| **Low-Query Mode** | `cert_ultra_low_sqdh_record.json` | `337` | **`2,551`** | **`3,001`** | **`5,889`** (`-62` vs paper's `5,951`) | `864.96 s` | `0x7776a546...e20e6dda` |

## Build & Run (Zero Python)

```bash
clang++ -O3 -std=c++17 -march=native quartic_vm.cpp -o quartic_vm

# Run all three full 256-bit SqDH-reduction benchmarks + 66/66 native Quartic assertions:
./quartic_vm maurer_wolf_256.qmw

# Run the zero-oracle Cheon x Maurer-Wolf candidate-intersection audit (0 SqDH, 4/4 assertions):
./quartic_vm zero_oracle_intersection.qmw
```
