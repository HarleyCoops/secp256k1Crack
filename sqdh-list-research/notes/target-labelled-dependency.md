# Squaring from one target-labelled relation dependency

This imports the useful extraction step from the
[Bochum construction](bochum-subexponential-audit.md) into our prime-order
setting. It removes the need to recover factor-base logarithms or force
the relation matrix to have full column rank. It is an alternative to the
inverse-functional wrapper, not a new decomposition engine or exponent.

## Extraction

For fixed input P=[a]G, sample independent uniform u_i,v_i in F_q and
decompose the target R_i=[u_i]G+[v_i]P. Verify each returned row:

    Σ_j C_ij F_j = [u_i]G + [v_i]P.

If the matrix has f columns, f+1 accepted rows suffice for a nonzero
left dependency λᵀC=0, regardless of its rank. Preserve slot labels when
the decomposition model uses separate factor bases per position.
Choose λ using C and independent solver randomness only. Put

    U=Σ_i λ_i u_i,        V=Σ_i λ_i v_i.

Summing the verified point rows gives [U]G+[V]P=O. When V≠0, set
d=−U/V, verify [d]G=P, and return [d]P=[a²]G.

The scalar field is F_q and every factor point here lies in the order-q
subgroup. For factor points outside that subgroup, a finite-field kernel
does not suffice in general: the paper's integer dependency handles
that cofactor issue.

## Why the denominator succeeds

The map (u_i,v_i)↦(u_i+a v_i,v_i) is a bijection. Thus, conditional on all
target points, the v_i are still independent and uniform. A deterministic
target-only decomposition and acceptance rule preserve this property;
independent solver randomness can be conditioned on as well. A nonzero
fixed λ then makes Σ_i λ_i v_i uniform in F_q, so V=0 with probability
exactly 1/q.

This requires that row selection and dependency selection do not inspect
the random labels directly. Selecting λ after examining v can destroy
the argument. The final point check remains sound regardless, but would
not restore the claimed success probability.

[SqDHTargetDependency.lean](../lean/SqDHTargetDependency.lean) checks the
point cancellation, squared-point readout, label-coordinate bijection,
and exactly q^(K−1) preimages of each scalar for a nonzero dot product on
K field labels. The full adaptive sampling and
stopping construction remains written mathematics.

## Kernel cost is a separate algorithm

The newer [scalar-moment construction](singular-moment-recovery.md) is the
preferred recovery wrapper here: it obtains the required ratio without
materializing a kernel vector, with O(K nnz(C)+K²) field operations when
K=f+1. Its one-batch success probability is at least 1−2K/q, including
random relation labels. Its recurrence is label-dependent, so its proof
uses scalar-projection minimality rather than applying the fixed-λ
argument above. Failed batches must be refreshed after bounded attempts.
The general singular-system option below remains a separate alternative.

The previous inverse-moment procedure assumes a nonsingular operator;
it cannot automatically find this nullspace vector. A dense kernel
computation costs O(f³) field operations. There is also a separately
justified sparse option.

Let K be the number of accepted rows and c<K the number of columns.
Pad Cᵀ with K−c zero rows to obtain a square K×K matrix A. Its kernel is
exactly the desired left kernel, and nnz(A)≤mK for m-term relations.
Kaltofen–Saunders give a randomized singular-system solver using
O(K log K) matrix-vector calls and O(K² log²K) additional field
operations, for a sufficiently large field, for example
q≥50K² log K. Their Section 4 samples the solution manifold by a
surjective linear projection. For Aλ=0 the ideal sample is nonzero with
probability at least 1−1/q; algorithmic failure is separately bounded.
Verify Aλ=0 and λ≠0 and repeat with independent coins as necessary.
[Kaltofen–Saunders, introduction and Section 4](https://kaltofen.math.ncsu.edu/bibliography/91/KaSa91.pdf).

Uniformity of accepted kernel vectors is not needed: every verified
nonzero λ independent of the labels gives the exact 1−1/q extraction
probability. The sparse solver, its preconditioning and its running time
are external inputs, not locally formalized here.

With K=f+1, the resulting kernel cost is Õ(mf²) field operations, plus
bit/record-access factors. For fixed m>2 and f=O(q^(1/m)), the field-size
condition holds eventually. Small cases can use dense elimination;
this note does not silently assume free extension-field coefficients.

For a fixed factor base with constant target coverage ρ, accepted-row
collection now costs O(f/ρ) expected decomposition calls, rather than
the O(f log f/ρ) calls used to force full rank in our earlier wrapper.
The total retains the same fixed-m exponent:

    S_m + Õ_m(f D_m(p)/ρ + f²).

This saves relation-collection overhead and simplifies its rank argument.
The absolute comparison with the old moment solver depends on the
respective logarithmic costs and constants. In the growing-arity Bochum
construction, sparse kernel extraction also replaces a cubic illustrative
linear-algebra cost by a quadratic one; the headline subexponential
rate remains unchanged. Neither improvement removes the unresolved
finite-size tensor-contraction cost.
