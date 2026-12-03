# Sparse single-target recovery of the squared point

Input: a generator G and P=[a]G on a prime-order elliptic curve over a prime
field. Output: [a²]G. All setup for one fresh input is charged. The identity
input P=O is returned as O immediately; a setup with empty factor base fails.

The structured-decomposition route can be improved from q^(3/m+o(1)) to
q^(2/m+o(1)) for each fixed m≥5. At m=7 the exponent improves from 3/7 to
2/7. This uses the same fixed-arity decomposition theorem audited in
[sqrt-barrier-audit.md](sqrt-barrier-audit.md); it changes relation collection
and recovery, not the upstream engine. The full runtime composition is a
written proof. It is not a concrete 256-bit attack estimate. The
[concrete engine audit](concrete-engine-cost-audit.md) identifies a huge
precomputed short-input table in the certified final machine; its
construction cost cannot be omitted from a 256-bit comparison.

Kaarelson's [upstream statement at the same pinned commit](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/README.md)
already gives p^(2/m+o(1)) for the full discrete-log algorithm. This note
improves our earlier dense wrapper and formalizes parts of its recovery;
it does not claim a new best asymptotic exponent.

A newer [target-labelled dependency wrapper](target-labelled-dependency.md)
needs only f+1 accepted rows and a nonzero left kernel vector; it removes
the full-rank requirement below. It uses a separately justified singular
system solver, so its end-to-end logarithmic costs should not be identified
with this inverse-functional procedure.

## Collect sparse rows without maintaining an echelon basis

On a covered isomorphic curve model, let A_1,...,A_f be the oriented factor
base, f=O(q^(1/m)), with unknown logarithms z_i. Let ρ>0 be the fraction of
group targets accepted by the deterministic decomposition algorithm. On a
positive fraction of models, ρ is bounded below by a constant depending on m.

For each trial independently choose an index i uniformly, a scalar r
uniformly modulo q, and a fair bit σ. Decompose

    R = [r]G + σ A_i.

For a verified decomposition with signed multiplicity row c(R), store

    (c(R) − σ e_i) · z = r.

There are at most m+1 factor occurrences per row. The target R is uniform
and independent of (i,σ). The algorithm does not inspect the current rank.

For the analysis only, let W be the current row span and d=f−dim W. At
least d standard basis vectors are outside W. For each such i and each
decomposable target, the two corrected rows differ by e_i; at least one
increases rank. Hence the conditional rank-increase probability is at least

    ρ d / (2f).

The integer deficiency decreases by exactly one on that event and never
increases. Therefore, after N independent trials,

    E[d_N] ≤ f (1−ρ/(2f))^N,
    Pr[rank is incomplete] ≤ f exp(−ρ N/(2f)).

N≥(2f/ρ) log(4f) suffices for rank success at least 3/4. The estimate is
conditional on every preceding history, so it does not assume independent
rank-increase indicators or uniformly random relation rows.

[SqDHObliviousRelations.lean](../lean/SqDHObliviousRelations.lean) checks the
omitted-basis count, the exact deficiency change, and the finite progress
count. [SqDHFiniteDrift.lean](../lean/SqDHFiniteDrift.lean) checks the
progress-count-to-mean bound and its geometric iteration, including the
failure indicator. Identifying the sampling state with these two generic
interfaces and converting the geometric bound to the displayed exponential
estimate are written steps here.

Write the resulting sparse system as C z = g. It has O_m(f log f) rows and
O_m(f log f) nonzero entries. Retain all verified rows; selecting a square
full-rank subset is unnecessary.

## A nonsingular operator without constructing a dense matrix

Choose independent uniform diagonal entries D_j in F_q and define

    B = Cᵀ D C,        b = Cᵀ D g.

If C has full column rank, the determinant of B is a nonzero polynomial in
the diagonal variables. Indeed, some f rows form an invertible matrix H.
Setting D to one on those rows and zero elsewhere gives B=HᵀH and
det(B)=det(H)²≠0. Equivalently, Cauchy–Binet gives

    det(CᵀDC) = Σ_{|J|=f} det(C_J)² ∏_{j∈J} D_j.

The selected-minor witness, nonzero determinant polynomial, degree bound
and singular-fraction bound are checked in
[SqDHDiagonalPreconditioning.lean](../lean/SqDHDiagonalPreconditioning.lean).
The full-row-span corollary derives the needed minor's existence within
Lean; the algorithm does not have to find or receive that minor.

The polynomial has total degree f, so its uniform failure probability is
at most f/q by Schwartz–Zippel. Using CᵀC without random diagonal weights
would not be justified over a finite field.

No entries of the dense operator B are formed. Apply B to a vector using
successive sparse products C, D, and Cᵀ. The identity C z=g gives B z=b
for every D; nonsingularity then identifies z=B⁻¹b.

## Read only the target functional

Independently blind the challenge and verify a decomposition

    P + [r₀]G = Σ_i c_i A_i.

This gives cᵀz=a+r₀. Instead of reconstructing every z_i, form the 2f
scalar moments

    s_j = cᵀ B^j b,       0≤j<2f.

Berlekamp–Massey returns the minimal scalar recurrence

    h₀ s_j + h₁ s_{j+1} + ... + h_d s_{j+d} = 0,

of degree d≤f. For invertible B it has h₀≠0, because it divides a matrix
annihilating polynomial whose constant term is nonzero. The scalar
recurrence can be strictly smaller than the vector recurrence; this is safe.

The inverse state B⁻¹b lies in the span of the forward Krylov vectors
b,Bb,B²b,... . Thus the scalar recurrence also holds at index −1, giving

    cᵀ B⁻¹b = −h₀⁻¹ Σ_{i=1}^d h_i s_{i−1}.

This inverse-state span statement and the functional readout identity are
proved in [SqDHScalarRecurrence.lean](../lean/SqDHScalarRecurrence.lean).
The strengthened finite theorem checks only f shifted equations, using
at most 2f moments when d≤f. It also proves a normalized certificate
always exists, and includes a Boolean checker for proposed coefficients.
See [finite moment certificates](finite-moment-certificates.md).
Efficient coefficient discovery still uses an external recurrence theorem;
soundness no longer requires trusting its implementation.

The primary algorithmic facts are in
[Kaltofen–Saunders, §2, pp. 2–4](https://kaltofen.math.ncsu.edu/bibliography/91/KaSa91.pdf):
the scalar minimal polynomial divides the vector/matrix minimal polynomial,
and the first 2f moments determine it in O(f²) field operations.
The negative-index functional readout above is our deduction.

Return the scalar candidate

    a' = −h₀⁻¹ Σ_{i=1}^d h_i s_{i−1} − r₀,

only after checking [a']G=P, and output [a']P. A false recurrence or a
singular trial can therefore never cause an incorrect accepted squared
point. A zero scalar sequence has recurrence h=1, with empty readout sum,
and is handled by the same formula.

[SqDHRelationCertificates.lean](../lean/SqDHRelationCertificates.lean)
checks that verified point relations and a transposed certificate produce
the target scalar, and that the check [a']G=P suffices to make [a']P the
correct squared point. Factor logarithms are not inputs to these theorems.

This needs 2f−1 applications of B to generate 2f moments. It uses the
target row c as a deterministic projection, removing the random projection
failure and the final vector-Horner phase of a full-vector Wiedemann solve.
It still recovers the target scalar internally. The saving is avoiding the
whole factor-log vector, not bypassing target scalar recovery.

## Full cost, including sequential access

Store the sparse triples in row and column order. To compute Cy, merge the
column-ordered triples with y, emit row-indexed products, sort those records
by row and sum consecutive records. Cᵀ uses the symmetric construction.
A fixed number of tapes can merge-sort in O(nnz(C) log nnz(C)) record moves,
with O(log q)-bit records. Thus no hidden random-access assumption adds an
extra factor f.

Berlekamp–Massey can use sequential polynomial scans and reversed moment
windows: O(f) rounds, each scanning O(f) field words. The challenge
functional evaluation, scalar verification and final multiplication fit
the same bound. Factor-index lookup by even a full scan per returned factor
fits within f² times logarithmic factors; no free lookup oracle is needed.

Let D_m(p)=p^o(1) be the fully charged per-query fixed-arity decomposition
time, including any interpreter or simulation overhead of the chosen
implementation. The total is

    S_m + O_m(f² polylog(q) + f log f · D_m(p)) = q^(2/m+o(1)),

where S_m includes construction of the fixed-m program and any hardcoded
finite tables. It is constant as q grows at fixed m, but cannot be dropped
from a finite-size comparison. The [engine audit](concrete-engine-cost-audit.md)
shows why this term is particularly significant for the certified machine.

The wrapper's working data have size O_m(f polylog(q)) bits. Total storage
also includes the upstream engine's workspace and the fixed program and
tables whose construction is charged in S_m. Engine workspace is bounded
by its time up to encoding costs and is asymptotically absorbed at fixed m;
this gives no small finite-size memory estimate. Factor enumeration, verified
relations, random scalar sampling, finite-field square roots, sparse
sorting, recurrence recovery and the final point are all charged. Expected
sampling routines can be capped with a constant probability loss.

On a good model, rank succeeds with probability at least 3/4, the diagonal
fails with probability at most f/q, and an independent blinded challenge
has decomposition probability at least ρ. A single capped trial therefore
has constant success for fixed m and large q. Checkable scalar certificates
allow independent repetitions for an expected-time always-correct algorithm.

The coverage argument requires fixed m, X=p^(1/m)≤√p, 3X<p, and X→∞.
These hold for fixed m≥2; the old m≥7 threshold only made 3/m<1/2.
The new exponent is below one half for m≥5. In particular:

| Fixed arity | Earlier dense wrapper | Sparse target-functional wrapper |
|---|---:|---:|
| 5 | q^(3/5+o(1)) | q^(2/5+o(1)) |
| 7 | q^(3/7+o(1)) | q^(2/7+o(1)) |
| m≥5 | q^(3/m+o(1)) | q^(2/m+o(1)) |

## Uniformity, limitations and the next cost question

The earlier [uniform-closure argument](../../semaev-last-fall-lean/research/semaev-fixed-arity-uniform-closure.md)
already gives a single verified-output Las Vegas machine with expected
q^o(1) time by dovetailing all finite machine descriptions. Replacing 3/m
by 2/m improves fixed-arity accounting, not that qualitative conclusion.
The uniform statement has no supplied rate, constants or crossover. It
does not provide an efficient executable routine at a fixed 256-bit prime.

The decomposition engine still dominates the unresolved concrete-cost
question. This investigation has not implemented that engine or proved a
better finite-size threshold. There is also no proof that the sparse
target-functional method is optimal. A lower total exponent at fixed m
would need a faster algorithm for these particular sparse relation systems,
or a different way of producing useful target information.

There is a precise reason merely asking for the square does not weaken this
linear-data requirement. On a nonempty affine solution set Cz=g, the value
(cᵀz−r₀)² is determined exactly when c annihilates ker C, which is also
exactly when cᵀz is determined. If an undetected direction has nonzero
readout, scaling it produces compatible readouts zero and one, whose
squares differ. This is proved in
[SqDHLinearRelationInformation.lean](../lean/SqDHLinearRelationInformation.lean).
It concerns information in the linear system only, not a lower bound for
native-coordinate algorithms or their running time.

Formalization is deliberately separated from these external complexity
inputs: the complete curve-coverage theorem, efficient coefficient
discovery and multitape cost composition remain outside the local
formalization. The diagonal Schwartz–Zippel bound, full-rank-to-minor
step and finite readout certification are locally checked.
