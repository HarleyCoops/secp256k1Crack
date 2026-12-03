# Bochum tensor-network ECDLP route: source and transfer audit

Reviewed 2026-12-03. Target in this directory remains: given `P = [a]G`, compute `[a²]G`. This note audits the published construction and selected Lean definitions; it does not rebuild the upstream Lean project, independently verify the external contraction theorem, or run ECC experiments.

## Pinned sources and version distinction

The inspected [paper](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/subexponential-ecdl.pdf) is **Version 1.0, December 2, 2026**, by Akshima, Bacho, Huang, Kiltz, Nishaburi, Nooripoor, Tittelbach, and Wiedijk. Its Git blob hash is `9d8bb7af97d9d77a6496e7d4a8da12483980f64f`, verified after downloading. The repository commit is `de03d4b7e49c94086d2132d87af71a3fbb7b528d`.

The [Lean README at that commit](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/README.md), blob `e7f8804d1d12173ae63a5d474e126147ce674aa1`, still describes numbering from November 30. Some numbering consequently differs: for example, counting/sampling is Lemma 17 in the December 2 PDF and Lemma 18 in the README. Page references below refer to the December 2 PDF, whose printed page numbers agree with PDF page positions.

## What the algorithm actually establishes

For a prime field of bit length `b`, the paper gives a classical Las Vegas ECDLP algorithm with expected time

`2^{O(b / (log b)^{1/4})}`,

**using the external Boolean tensor-contraction theorem as an input**. This is an explicit subexponential asymptotic rate, not a practical secp256k1 running time. The paper itself labels the result conditional and galactic (pp. 3–6).

The master theorem (Theorem 2, p. 10) applies to a finite abelian ambient group of known order `n`, an injective `ℓ`-bit representation, a base of known order `r`, and a supplied compact encoding of the group-operation relation. If that encoding has `s` edges, the algorithm costs

`poly(s, n^{1/m}) · T(c m s)`, for `2 ≤ m ≤ s`,

where `T` is the contraction decision solver's time and `c` is an absolute construction constant. The remaining setup, hashing, relation storage, integer linear algebra, and extraction are charged in the written analysis (pp. 24–26). This is a separate engine from the Kaarelson fixed-arity machine in our existing notes; its constants should not be identified with that machine's particular decision-tree setup cost `S_m`.

The external theorem used here (Theorem 1, pp. 8–9) computes the exact number of satisfying bit assignments in time `2^{O(s/√log s)}` and polynomial space. Its inputs are networks with `s` edges, degree `O(s^{9/10})`, polynomially many vertices, polynomial total description length, and **uniformly polynomial-time evaluable vertex predicates**. These predicates are given succinctly, not by their full truth tables. The paper explains how to obtain bipartite networks by subdivision and recover the exact integer count from a sufficiently large modular count. The other literature review must check this precise interface against the external theorem; ordinary subexponential SAT alone is not the stated input.

The key encoding result is Theorem 3 (p. 11, construction pp. 13–20): `d`-bit multiplication has at most `550(d+1)` edges and degree at most `136(d+1)^{3/4}`. Two stages of blocked Fourier transforms keep the number of communicated bits linear while allowing each vertex to perform polynomial-time work on a moderately large block. This is not a claim of a linear-size bounded-fan-in Boolean multiplication circuit. Modular arithmetic, point addition, and hashed membership then have linear edge size. A direct scalar-multiplication encoding has about `b²` edges and loses the desired asymptotic saving; the relation-search reduction is essential (p. 5).

Putting `T(s)=2^{O(s/√log s)}` into the master theorem gives

`2^{O(log n/m + m s/√log s)}`.

For curve addition `s=O(b)` and `log n=O(b)`, choosing `m≈(log s)^{1/4}` gives the displayed headline bound. The polynomial cost of relation processing affects constants in the exponent, not this `1/4` logarithmic power.

## Relation generation and the useful extraction primitive

Sections 5.1.1–5.1.4 (pp. 22–26) use independently hashed, slot-labelled factor bases. Read each encoded group element as an integer, choose a prime `h` in `[2^ℓ,2^{ℓ+1})`, and let

`F_i = { A : (α_i enc(A)+β_i mod h) < τ }`, with `α_i≠0`.

If the expected size `L=nτ/h` is at least `max(n^{1/m},10m)`, every fixed target has a decomposition into one element from each `F_i` with seed probability greater than `2/5`. This is a proved second-moment coverage calculation, not a smoothness heuristic. Factor bases are not enumerated: only points actually found in relations become columns. A decomposition is found by fixing its bits through at most `mℓ+1` calls to a contraction decision solver on `O(ms)`-edge networks.

For our notation, choose independent uniform labels `u_k,v_k mod q` and seek

`[u_k]G + [v_k]P = Σ_i A_{k,i}`.

Build the incidence matrix `M` with columns `(i,A)`, preserving the slot even when a point occurs in several bases. Once the number of relations exceeds the number of distinct occurring columns, a nonzero left dependency exists. The paper takes a primitive integer vector `λ` with `λᵀM=0`. Put

`U=Σ_k λ_k u_k`, `V=Σ_k λ_k v_k`.

Then `[U]G+[V]P=O`, so for `V≠0 mod q`,

`[a²]G = [−U/V]P`.

The extraction probability is rigorous: conditional on the seed and the full sequence of target points, the `v_k` remain independent uniform residues. The decomposition procedure and the choice of dependency must depend only on that seed, those targets, and independent solver coins—not directly on the sampled scalar labels. A primitive `λ` makes `V` uniform modulo the base order. Thus the unit probability is `φ(r)/r`, and for prime `q` it is `1−1/q`. The complete trial succeeds with probability at least `φ(r)/(10r)`.

Acceptance and early stopping do not spoil this independence. Presample all `B` pairs and write `w_k=u_k+a v_k`. The map `(u_k,v_k)↦(w_k,v_k)` is bijective. Conditional on the entire target sequence `[w_k]G`, the selected successful indices, the stop after `K₀` accepted relations, the incidence matrix, and the dependency are determined without inspecting the `v_k`. Thus the labels on the selected rows are still independent and uniform. Independent randomized decomposition coins can also be fixed in this conditioning. A kernel procedure that directly inspects the labels requires a different probability argument.

**Transfer to secp256k1.** Since the entire ambient group has prime order `q`, a nonzero left kernel vector over `F_q` suffices: coefficients can be reduced modulo `q` without affecting cancellation of any factor-base point. This simplification is a deduction here, not a quoted Lean theorem. It does not apply unchanged when factor-base points lie outside the order-`q` subgroup; there the paper's integer dependency avoids a real cofactor issue.

This gives a useful alternative wrapper to our full-rank factor-base-log recovery: obtain one dependency, then multiply the input point by `−U/V`. It needs neither factor-base logarithms nor a full-rank relation matrix. It still needs an actual decomposition algorithm and an actual kernel computation. The classical sparse-kernel theorem below supplies a separate external implementation route. Our existing inverse-moment procedure assumes a nonsingular operator and cannot simply be declared a solver for this potentially rank-deficient homogeneous system.

The paper does **not** prove a quadratic sparse kernel bound here. Lemma 12 (p. 24) invokes polynomial-time Smith normal form to obtain a primitive integer dependency; Lemma 15 absorbs the cost into `poly(B,s)` without specifying that polynomial's degree. Page 6's illustrative prime-order estimate uses a `2^{3b/7}` linear-algebra cost. For `K` rows and fewer than `K` columns over `F_q`, ordinary dense Gaussian elimination gives a simple `O(K³)` field-operation upper bound and `O(K²)` field-element storage. The matrix initially has exactly `m` nonzero entries per row, but retaining that sparsity advantage through nullspace computation is a separate algorithmic task.

### Classical sparse-kernel implementation input

[Kaltofen–Saunders (1991)](https://kaltofen.math.ncsu.edu/bibliography/91/KaSa91.pdf), §4, Lemma 3 and Theorem 4 (printed p. 10), prove uniform sampling of an affine solution space. The introduction gives the conservative bound `O(n log n)` matrix-vector calls plus `O(n² log² n)` field operations when the field has at least `50n²log n` elements. This is a separate classical algorithmic input, not a local Lean runtime theorem.

For our matrix `M∈F_q^{K×c}`, `c<K`, pad `Mᵀ` with zero rows to obtain a square `A` of dimension `K`. Each matrix-vector product costs `O(mK)` field operations. Its nullspace is nonzero. After successful rank preconditioning, the sampler constructs a surjective linear projection `w↦w−y_w` onto `ker A`; a fresh uniform `w` therefore maps to zero with probability `q^{−dim ker A}≤1/q`. Reject zero vectors and verify `Aλ=0`. Algorithmic failure probabilities can be added to this rejection probability, so constant-success attempts give expected `Õ(mK²)` field operations in the stated field-size regime. At `K=O(mq^{1/m})`, that regime holds eventually for every fixed `m>2`.

No exact uniformity of the **accepted** dependency after all solver checks is required. Verification may bias its distribution, but its randomness still does not inspect the relation labels; conditional on any returned nonzero dependency, `V` is uniform. Thus this composition preserves the extraction argument. It does not improve the tensor solver's concrete crossover.

This is also an exact singleton SqDH algorithm once its ECDLP computation completes. It does not supply an independently cheaper probabilistic square list, a low-rank square-coordinate kernel, or a way to evaluate a hidden coefficient syndrome for free.

## Curve scope and concrete thresholds

Corollary 2 (p. 12) covers nonsingular short-Weierstrass curves over prime fields `p>3`, any cofactor, and a base of known order. The target must belong to the base's cyclic subgroup. The master theorem uses the ambient group order; for elliptic curves that order is computable by the standard point-counting step discussed in the paper. No special `j=0` or small-cofactor hypothesis is needed, so secp256k1 fits. The claimed gain over generic square-root search is asymptotic when `log r=Θ(b)`. A bound subexponential in the ambient field length need not beat square-root search for a much smaller subgroup.

Two different scale estimates must not be conflated:

- Page 4 says the external contraction proof's chosen parameters can start giving a saving only at roughly `s≥2^{2^{17}}` network edges.
- Page 6 estimates an ECDLP crossover for one `m=7` implementation. Its relation-collection exponent is approximately `b/7 + 10^7 b/√log₂ b`, and dense linear algebra costs about `2^{3b/7}` bit operations. Matching the first expression to rho's `b/2` gives `log₂ b≈10^{15}`.

These are proof-parameter and implementation estimates, not lower bounds against future encodings or solvers. They establish no improvement at 256-bit or other deployed curve sizes. The paper's polynomial-space guarantee is for a contraction call; storing and processing the entire relation collection is a separate cost.

## What the Lean development verifies

Directly inspected at the pinned commit:

- [EC/PointAdd.lean](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/EC/PointAdd.lean): `EC.Points W` is `W.toAffine.Point`, and the point-addition relation uses Mathlib's actual group law.
- [Master/EllipticCurve.lean](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Master/EllipticCurve.lean): the curve specialization `EC.dlog_spec` uses this representation and the constructed addition encoding.
- [Master/Theorem.lean](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Master/Theorem.lean): `IsDlogSolver` asserts soundness, the finite-trial failure count, query count, and admissibility/edge count of every query.
- [BTN/Solver.lean](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/BTN/Solver.lean): a `ContractionSolver` promises correct yes/no answers on admissible networks and has **no time field**. An exact finite-search solver exists without the external fast-contraction theorem.
- [Verify.lean](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Verify.lean): build guards request exactly `propext`, `Classical.choice`, and `Quot.sound` for the main results. This audit inspected those checks but did not independently execute the upstream build.

The formalization is substantial: it links real curve arithmetic, compact encodings, probabilistic relation collection, and extraction. Its scope is nevertheless exactly a correctness-and-query reduction. Predicate evaluation time, description length, hashing/sampling cost, group-operation cost, integer-kernel cost, and expected-time repetition are outside its Lean cost model. Networks, some constants, and the integer dependency use noncomputable choices; there is no executable fast ECDLP implementation in this artifact. Appendix D, especially pp. 48–50 and 56–57, explicitly records these boundaries.

The prime-order, label-oblivious **one-dependency extraction** interface is now isolated in [the local construction](target-labelled-dependency.md), with point recovery, label shear and finite dot-product counts checked in Lean. Its external sparse-kernel costs are compared with the current target-functional wrapper there. The paper does not remove the need for a quantitatively usable decomposition solver at the requested field size.
