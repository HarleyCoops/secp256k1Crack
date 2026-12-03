# Other research connections to squared-point recovery

The strongest asymptotic upper bound found is recorded separately in
[sqrt-barrier-audit.md](sqrt-barrier-audit.md). The mechanisms below suggest
direct approaches, but currently do not establish another fresh-input
sub-square-root algorithm.

## Sparse moment recovery and the parity identity

Our [sparse permanent readout](../../resource-bounded-asymmetry/research/tensor-pricing/sparse-permanent-adaptive-score-readout.md)
recovers at most R tags from 2R computable moments using a Hankel/locator
procedure and root splitting. It has both a support bound and a way to
compute its moments. Transferring it to SqDH requires both ingredients.

There is an exact cancellation identity. For odd q, work in any additive
group of characteristic two (for example fixed-length bit strings under
XOR), and let Encode be any map from curve points into that group. Then

\[
 \bigoplus_{t\in\mathbb F_q}
     \operatorname{Encode}([2t]P-[t^2]G)
       =\operatorname{Encode}([a^2]G).
\]

The involution t↦2a−t pairs equal summands. Its only fixed point is t=a,
so every other term cancels. All summands are computable from P and known
scalars. This is proved in
[SqDHQuadraticParity.lean](../lean/SqDHQuadraticParity.lean).

Literal evaluation takes q terms. A recurrence generates successive
candidate points with constant group work per term, so this is an O(q)
identity-based algorithm, not a sub-square-root method.
The one-sparse final support does not make the compressed moments cheap:
a moment already encoding the output may be exactly the unknown answer.

This is the same distinction made in our
[indexed norm/diagonal readout note](../../resource-bounded-asymmetry/research/meta-complexity-review/indexed-kt-norm-quotient.md):
a compact source expression need not have an inexpensive coefficient
extraction procedure.

## Approximate kernels with two independent masks

Let f(s)=x([s]G)^B for s≠0 and choose a computable kernel K(s,t).
For example K(s,t)=v(s)^T A^(-1)v(t), with public landmarks and
v_i(s)=f(t_i s). These feature vectors are computable from the point [s]G.

Suppose K(s,t)=f(st) on a fraction ε of independent uniform nonzero pairs.
For a fixed nonzero input P=[a]G, sample independent uniform u,v≠0.
Evaluate K(au,av) using [u]P and [v]P; no scalar a is needed.
The pair (au,av) is uniform and independent, so the tag is correct with
probability ε for every fixed input.

Decode the tag into candidates for [uv a²]G, then multiply each candidate
by (uv)^(-1). If B is coprime to p−1, inverse powering gives the abscissa
and at most two nonidentity curve lifts. P=O is handled separately.
All setup, feature evaluation, structured bilinear evaluation, tag decoding,
subgroup filtering and explicit output costs must be charged.

This avoids the invalid inference that average matrix agreement implies
diagonal accuracy. It also improves on reciprocal masks, which only sample
pairs with square product. The two independent masks sample every pair.

An efficiently evaluable kernel with sufficient agreement and cost
o(ε sqrt(q)), including setup appropriately, would be a useful list source.
To turn the lists into a reliable answer, use the existing independent
outer affine blinding and repeated-list selector. Multiplicative masks
alone do not prevent systematic spurious scaled answers. Its sufficient
small-error regime also requires L/ε much smaller than sqrt(q).

The sampling bijection and cost target are written deductions here; no
small-rank approximation or kernel-construction algorithm is established,
and this probability analysis is not newly Lean-formalized.

For the truncated landmark kernel with r landmarks, fitting the training
rows and columns only guarantees
ε≥2r/(q−1)−(r/(q−1))², before constant symmetry factors.
This gives r/ε on the order of q. We need substantial agreement outside
those rows and columns: with quasi-linear Hankel work, the quantitative
target is r polylog(q)/ε=o(sqrt(q)). For r=q^α and ε=q^(−β), this
requires α+β<1/2. It is an upper-bound research target, not a proved
property of the curve's coordinate kernel.

## Planted-grid and paired-coordinate mechanisms

Our [planted-grid decoding note](../../resource-bounded-asymmetry/research/tensor-pricing/planted_grid_decoding.md)
uses low-degree elimination with feedback. A transfer would encode the
actual elliptic-curve scalar-multiplication constraints and prove that
degree D suffices to isolate the square (or a small candidate list).
For V variables, the width binomial(V+D,D) must be charged. The existing
grid theorem does not prove a suitable D for this family.

The [theta-lift theory](../../theta-lift-owf/theory.md) needs small computable
separating coordinates. The trivial delta-function basis indexed by all
scalars has dimension q and supplies no saving.

The [isogeny differential readout](../../semaev-last-fall-lean/research/semaev-isogeny-norm-differential-readout.md)
extracts metadata quickly once a suitable map is supplied. Constructing
such a map taking G to P is still missing.
