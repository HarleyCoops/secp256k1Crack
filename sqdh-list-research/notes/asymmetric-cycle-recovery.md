# Asymmetric factor bases with graph elimination

Let the whole ambient curve group be cyclic of prime order \(q\), with public
generator \(G\) and input \(P=[a]G\). For any fixed \(m\ge3\), this construction
outputs \([a^2]G\) with constant success per bounded trial in time
\(q^{2/(m+2)+o(1)}\) if the fully charged weighted contraction cost is
\(q^{o(1)}\). At \(m=3\) this improves the symmetric singleton exponent from \(1/2\) to \(2/5\). The comparison concerns this
family of constructions and its stated cost model.

Two large factor bases supply the endpoints of a bipartite graph. Short
cycles eliminate their columns, so the expensive recovery runs only on
the smaller bases. This note gives the probability and runtime arguments.
It uses the same weighted contraction theorem and singular moment
recovery as the [symmetric construction](sparse-factor-base-balance.md).
Graph recombination of two large columns is the classical double large
prime idea. Here the two vertex sets come from independent hash slots, and
the short-cycle guarantee uses a deterministic partition of the observed
graph. Earlier applications use smooth divisors on higher-genus curves.
[Gaudry–Thomé–Thériault–Diem](https://eprint.iacr.org/2004/153.pdf),
[Diem](https://arxiv.org/pdf/math/0606607).

## Factor bases and sampling

Use independent affine permutation hashes with the same prime modulus and
slot-specific thresholds. Write \(L_i=q\tau_i/h\) for the mean size in
slot \(i\), \(V_0=\prod_i L_i\), and \(\mu=V_0/q\). For fixed \(R\), let
\(Z_R\) count its ordered decompositions with one point from each slot.

The first moment is \(\mu\). For two distinct decompositions of \(R\), let
\(D\) be the set of differing slots. The one-element case is impossible.
For fixed \(D\) of size \(d\), the checked tuple-pair bound gives at most
\(q^{m+d-2}\) pairs. The probability a pair survives all slot tests is
at most \(\prod_i (L_i/q)\prod_{i\in D}(L_i/q)\), by independent seeds
across slots and the affine pair bound within each slot. Summing over
\(D\), then over targets, gives

\[
 \mathbb{E}K \le \frac{V_0^2}{q} H,\qquad
 K=\sum_R Z_R(Z_R-1),\qquad H=\prod_i(1+1/L_i).
\]

The actual affine seeds give \(\operatorname{Var}|F_i|\le L_i\), with
their means and the variance bound checked in
[SparseHashMoments.lean](../upstream/bochum-port/ECDLog/Master/SparseHashMoments.lean).
By Chebyshev and the union bound, the chance that any slot differs from
its mean by more than \(L_i/(2m)\) is at most \(4m^2\sum_i1/L_i\).
Assume \(\min_i L_i\ge32m^3\) and \(\mu H\le1/32\). Markov gives
\(\Pr[K> V_0/4]\le1/8\), so at least \(3/4\) of seeds meet both bounds.
For such a seed the total number of tuples is at least
\(V_0(1-1/(2m))^m\ge V_0/2\), and therefore at least \(V_0/4\) targets
have exactly one decomposition.

Compose the same point-sum network with a membership gadget for each slot
threshold. Unique extensions and the edge and degree bounds follow from
the same composition, since the bounds are uniform in the thresholds.
A weighted contraction counts decompositions exactly and recovers the
sole ordered tuple when the count is one. Let \(T\) cover one target
attempt with all per-target work, including contraction setup, precision,
local entries, point arithmetic and bit operations.
The actual EC encoding and decoder accept a threshold function in
[SingletonReadout.lean](../upstream/bochum-port/ECDLog/EC/SingletonReadout.lean).
Lean checks that a count of one gives the unique actual curve-point tuple
with the required slot memberships and sum.

Let the first two means be \(B\) and the remaining \(m-2\) means be \(L\).
Use \(N=\lceil16B\rceil\) accepted rows, with a cap of
\(\lceil8N/\mu\rceil\) independent attempts. In each attempt form
\(R=[u]G+[v]P\) with \(u,v\) independently uniform in \(\mathbb F_q\).
Accept only a singleton decomposition. On a good seed the expected
acceptances in the full cap are at least \(2N\) and the variance is at
most the mean. Chebyshev bounds collection failure by \(2/N\). Stop at
the first \(N\) accepted rows. Form all graph data and choose the
remaining rows using the seed and accepted targets and witnesses.
Conditional on these data and the stopping rule, the accepted \(v\)'s
are independent uniform scalars because \((u,v)\mapsto(u+av,v)\) is a
bijection.

## Enough short cycles in any observed graph

The first two slot points of a row form the endpoints of its edge.
Give every occurrence its own edge ID, including repeated tuples or
targets. The good-seed vertex budget in these slots is at most
\(4B\le N/4\). Parallel edges are allowed and the slot labels rule out loops.

In the residual graph, take a ball around any nonisolated vertex, using
breadth-first search. Let \(\operatorname{vol}(A)\) be the sum of residual
degrees of a ball's vertices and \(\partial A\) the number of residual
edges crossing its boundary. Stop at the first radius for which
\(\partial A\le\operatorname{vol}(A)/8\).
If this fails at one radius, every boundary edge contributes to the
degree of a new vertex at the next radius, giving volume growth by a
factor greater than \(9/8\). The volume never exceeds \(2N\), so the
first stopping radius is \(O(\log N)\). Keep the breadth-first tree and
all other edges internal to the ball. Delete the ball and discard its
boundary before proceeding. Isolated vertices can be processed alone.
The sum of residual volumes of the deleted balls is at most \(2N\).
Internal edges contribute twice and discarded cut edges once. The total
number of cut edges is therefore at most \(N/4\). The retained trees use
at most the total vertex count, so at least \(N/2\) kept edges are
outside the trees.

Build the balls with a queue and active vertex flags. On adding a layer,
scan the adjacency list of each new ball vertex, adjusting the boundary
count as edges acquire a second in-ball endpoint. Keep residual degrees
by decrementing neighbors on deletion. Each vertex whose adjacency
list is scanned has entered the current ball and will be deleted.
The next frontier can be queued without scanning its adjacencies.
Search-specific markers let a new search discard the previous frontier
without a global reset. Total graph work is \(O(N+\#\text{vertices})\)
after indexing point words. Sorting and comparing point words add only
polynomial bit and logarithmic factors.

A kept edge outside its ball's tree supplies a fundamental cycle of
length \(O(\log N)\) using its tree path. Negate the right slot
columns to turn the first two blocks into an oriented incidence matrix.
The signed edge row combination on each cycle cancels both blocks.
Its coefficient at its own edge outside the tree is \(1\), and all
other non-tree coefficients are zero.

## Residual equations and square recovery

Choose \(n=\lfloor2(m-2)L\rfloor+1\) such cycles, which is possible
when \(n\le N/2\). The total number of occupied small-slot columns on a
good seed is at most \(2(m-2)L<n\). Express every retained small-slot
point as a scalar multiple of \(G\) for the proof, and call the vector
of those unknown scalars \(z\). The per-edge equations on both large
and small slots had right-hand side \(u+av\). After cancellation the
new equations are \(C'z=u'+av'\), where \(u'\) and \(v'\) are the same
signed combinations of the corresponding edge labels. Each residual
row has at most \(O((m-2)\log N)\) nonzeros, with coefficients in the
scalar field. Sparse moment recovery accepts these signed counts.

Fixing tree labels and all unused labels leaves the map from the pivot
labels to \(v'\) a translation, hence a bijection. The residual labels
\(v'\) are jointly uniform even when cycles share tree edges.
[SqDHCycleLabelTransfer.lean](../lean/SqDHCycleLabelTransfer.lean)
checks the shear and its exact fiber cardinality, as well as the
residual linear equations when the large blocks cancel.

The [singular moment recovery](singular-moment-recovery.md) applies with
\(n\) rows and fewer than \(n\) small-slot columns. It supplies
\(d=a\) with probability at least \(1-2n/q\), using independent
preconditioning and projection randomness. Check \([d]G=P\) before
returning \([d]P\). Repeat bounded trials with a fresh seed and labels.
Combining the good seed probability, batch collection, and conditional
recovery gives
\[
  \Pr[\text{success}]\ \ge\ \frac34(1-2/N)(1-2n/q).
\]
Reject out-of-budget observed vertex or small-column counts, or an
insufficient number of cycles. These checks accept every completed
batch on a good seed.

## Charged cost

Since \(\mu=B^2L^{m-2}/q\), collection costs
\(O(qT/(B L^{m-2}))\). Graph construction costs \(\widetilde O(mB)\)
including already collected rows, indexing, and edge and vertex sorting.
Computing \(n\) short cycle rows costs \(\widetilde O(mn)\). The sparse
singular readout costs \(O(n\,\operatorname{nnz}(C')+n^2)\) field
operations, giving \(\widetilde O(m^3L^2)\) under the row-size bound.
No factor base is enumerated. Public setup and field-bit costs are
charged as in the symmetric construction. The tilde hides logarithmic
factors in the stated input sizes and field-operation bit overhead.
The graph, collected rows and residual sparse matrix require
\(\widetilde O(mB+mn)\) space in addition to the peak space for one
contraction and its setup. The original graph needs to be retained until
the chosen cycle rows have been formed.

With \(m\) fixed, take \(L\) of order \(c q^{1/(m+2)}\) and \(B\) of
order \(L^2\), with \(c>0\) a sufficiently small fixed constant.
The threshold for each slot can be rounded to an integer, changing
each size mean by at most \(q/h\le1\) because the point encoding is
injective. For example, compute the integer root of \(q\) and divide
by a fixed power of two, then square it for the large means. This keeps
\(\mu\) bounded above by a small constant and below by a positive
constant, with \(H\to1\). With all target work \(T=q^{o(1)}\), total
cost is \(q^{2/(m+2)+o(1)}\).

If \(T=q^{\theta+o(1)}\) with fixed \(0\le\theta<1/m\), an alternative
balance has \(L=q^{(1+2\theta)/(m+2)+o(1)}\) and
\(B=q^{(2-(m-2)\theta)/(m+2)+o(1)}\), with the constant in \(\mu\)
again small. This gives exponent \(2(1+2\theta)/(m+2)\), below the
corresponding symmetric balance \(2(1+\theta)/(m+1)\) in this range.
Keeping \(B=L^2\) while balancing \(qT/L^m\) directly with \(L^2\)
would make \(\mu\) grow with \(T\) and lose the singleton bound.
At \(m=2\), one graph cycle already gives a labelled dependency and
the boundary \(B\) of order \(\sqrt q\) gives square-root scale.
The contractor's growth with \(m\) still governs the growing-arity
subexponential rate. A concrete curve-size comparison still requires
a justified finite-size contractor estimate.

## Explicit secp256k1 sampling budget

The order (q) is just below (2^{256}), so the asymptotic term
(q^{2/5}) is about (2^{102.4}). [SEC 2, section 2.4.1](https://www.secg.org/sec2-v2.pdf#page=13)

For one conservative instantiation of the proof, take the nominal small
mean (L_0=lfloor(q/64)^{1/5}floor) and nominal large mean (B_0=L_0^2).
Round each threshold down so the actual mean differs by less than one.
The collision condition holds since
(32(B_0+1)^2(L_0+1)le q). Use (N=16B_0), (n=2L_0+1)
and (mu_{m lo}=(B_0-1)^2(L_0-1)/q) in the attempt budget.
Lean verifies the following integer choices and inequalities.
[SqDHSecp256k1Ledger.lean](../lean/SqDHSecp256k1Ledger.lean)

| Quantity | Approximate size |
| --- | ---: |
| Accepted rows per completed batch | (2^{104}) |
| Cycle rows used in recovery | (2^{51}) |
| Target attempts allowed per trial | (2^{113}) |

Each target attempt charges one weighted contraction and its accompanying
work. The trial also charges storing the batch, graph work, and the sparse
solve. The numbers are conservative counts from the proof and no curve-size
estimate for the contraction has been established.

[SqDHAsymmetricCost.lean](../lean/SqDHAsymmetricCost.lean) checks that the
stated rarity, collection, graph and sparse-solve exponent inequalities
have the claimed optimum within this cost model.
