# Finite moment certificates and adaptive recovery

Let B be the injective f-dimensional normal operator from
[sparse single-target recovery](sparse-single-target-recovery.md), with
right-hand side b and target functional out. Define s_j=out(B^j b).

## A finite, checkable recovery certificate

For proposed coefficients h₀,...,h_d, it suffices to check h₀≠0 and

    h₀ s_k + Σ_{i=1}^d h_i s_{k+i} = 0       for 0≤k<f.

Then

    out(B⁻¹b) = −h₀⁻¹ Σ_{i=1}^d h_i s_{i−1}.

When d≤f these equations use only the first 2f moments. They need no
assumption about an infinite fitted sequence or the algorithm producing
the coefficients. Cayley–Hamilton places every forward Krylov vector in
the span of the first f; injectivity places the inverse state in that span
as well. The f checked equations therefore kill the relevant defect on
the inverse state.

[SqDHScalarRecurrence.lean](../lean/SqDHScalarRecurrence.lean) proves this
finite soundness statement, implements finiteRecurrenceCheck as a Boolean
check of the equations, and proves checked_inverse_functional. It also
proves that a certificate with h₀=1 and d=f always exists. Equivalently,
the normalized Hankel system

    H[k,i]=s_(k+i+1),     H h = −(s₀,...,s_(f−1))

is consistent. H can be singular; the zero-moment sequence is an immediate
example. Every solution works. A generic cubic solver would lose the
sparse wrapper's time improvement, so efficient coefficient discovery
still uses a recurrence or structured-system algorithm.

Checking a proposed certificate directly costs O(f(d+1)) field operations,
including the d=0 case. For f≥1 and d≤f, this is within the existing f²
budget and separates correctness from
coefficient-discovery software. The full runtime theorem for that
discovery algorithm remains external.

## Safely stopping earlier

One can try a recurrence fitted to a shorter prefix before the finite
certificate is available. Compute its predicted functional y, set
a'=y−r₀ to subtract the challenge blind, and check [a']G=P. Accepting only after this check
still returns the correct [a']P=[a²]G, by
[SqDHRelationCertificates.lean](../lean/SqDHRelationCertificates.lean).
A misleading short recurrence causes a rejected candidate, not an
incorrect accepted point.

For bit costs, let W be the cost of an operator application and scalar
observation, V the scalar-verification cost, and F an upper bound on the
cost of a field operation. Two cost guarantees must be kept distinct:

- Let r be the degree of the true scalar minimal recurrence. At doubling
  checkpoints, recurrence recovery has enough data by fewer than
  4 max(1,r) moments, with a final cap of 2f. Reuse the streamed moments.
  Write r₊=max(1,r). The cost is O(r₊·W+r₊²·F+log(r₊+1)·V).
  The r=0 case is the
  identically zero sequence.
- To stop at the first successful arbitrary prefix R, maintain the
  recurrence incrementally and verify every prefix. The cost is
  O(R·W+R²·F+R·V). Doubling does not
  guarantee this bound in terms of an accidentally successful skipped
  prefix, since a false fitted recurrence's correct prediction need not
  persist at later prefixes.

The finite certificate and final point verification are locally checked.
The early-stopping cost and the standard 2r-moment recurrence-recovery
guarantee are written deductions using the external recurrence theorem.
No useful upper bound r≪f is established for the actual relation matrices.

## Sparse support and connected components

Since B=CᵀDC is symmetric, moments can instead be streamed from the sparse
challenge vector c, observing against b. Its initial support has at most
m factor entries. Form the factor co-occurrence graph: connect columns
appearing together in a relation row. Each step stays within neighbors
of the previous support, and distinct connected components never mix.

Thus only components meeting supp(c) contribute to the functional.
Restricting to those components gives a smaller exact invariant state
space when such components exist. On a nonsingular B the restriction is
also nonsingular, so the same finite-certificate theorem applies with its
smaller dimension. Graph construction and all discarded-data processing
must still be charged.

An indexed sparse implementation may process only active adjacency lists
in early steps. The number of structural nonzeros in B is at most the sum
of squared relation supports, O_m(f log f). This does not imply a better
worst-case exponent: supports may expand quickly, and the graph may have
one component. On a strict multitape machine, locating scattered lists
can require a full scan or separately charged sorting, so retain the full
W bound unless a locality argument is supplied.

These are refinements of the recovery stage. They do not remove the
[concrete decomposition-engine cost](concrete-engine-cost-audit.md).
