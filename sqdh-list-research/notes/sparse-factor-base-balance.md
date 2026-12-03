# Sparse factor bases and unique decomposition targets

This changes the factor-base size in the target-labelled dependency construction. Independent slot bases smaller than q^(1/m) cover fewer targets, but a constant fraction of ordinary sampled seeds have many uniquely decomposable targets. The existing network can count and recover a unique decomposition in one weighted contraction, with no added isolation wires. Balancing the resulting relation-search cost against sparse recovery gives the fixed-arity bound q^(2/(m+1)+o(1)), when the fully charged contraction cost is q^o(1).

This is the standard sparse-factor-base balancing principle applied to the available contraction engine. It is not a novelty claim, a better exponent than all choices of arity, a practical curve-size estimate, or a new growing-arity headline bound. The full probability and cost composition below is written mathematics. The equal-sum tuple-pair count, finite seed concentration from explicit moment inputs, and the actual weighted network-to-singleton readout are Lean-checked, with their scopes recorded below; they do not constitute a formalized runtime theorem for this whole construction.

## Model and public parameters

Assume the ambient curve group G itself is cyclic of known prime order q, with public generator G0 and challenge P=[a]G0. For the compact arithmetic encoding, use a nonsingular short-Weierstrass curve over a prime field p>3, field bit length b and an injective ℓ-bit point representation. In the existing implementation ℓ=2b+1. All setup, target formation, sampling, network descriptions, entry evaluation, contraction, relation storage, recovery and verification are charged.

Choose m≥2, the existing prime hash modulus h with 2^ℓ≤h<2^(ℓ+1), and an integer threshold 1≤τ≤h. Slot i has an independent uniformly sampled affine-permutation seed (α_i,β_i), with α_i nonzero. Its factor base is

    F_i = {A in G : (α_i enc(A)+β_i mod h)<τ}.

Write L=qτ/h and μ=L^m/q. No factor base is enumerated. The threshold is part of the existing compact membership test. The exact upstream single and pair hash counts imply

    E|F_i|=L,       Var|F_i|≤L.

Distinct points have nonpositive membership covariance within a slot, and different slot seeds are independent. [Exact hash-count identities](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Master/Basic.lean).

## A global collision bound

For a fixed target R, let Z_R count ordered tuples (A_1,...,A_m) with A_i∈F_i and sum A_i=R. Its exact mean over seeds is μ.

For two distinct ordered tuples summing to R, let D be the set of differing slots, with |D|=d. The case d=1 is impossible by cancellation. For a specified D with d≥2, there are at most q^(m+d−2) such tuple pairs: choose their common coordinates, all but one of the first tuple's coordinates in D, and all but one of the second tuple's coordinates in D. The two remaining coordinates are determined by the two sum constraints. Requiring every coordinate in D actually to differ can only decrease this count.

The pair passes the slot membership tests with probability at most (L/q)^(m+d). Therefore

    E[Z_R(Z_R−1)]
      ≤ sum_(d=2)^m binom(m,d) L^(m+d)/q²
      ≤ μ²(1+1/L)^m.

Set C_L=(1+1/L)^m and let K=sum_R Z_R(Z_R−1) be the total number of ordered collisions. Summing over all q targets gives

    E K ≤ C_L μ L^m.

This derivation uses the exact affine pair probabilities, not independent membership within one factor base, a Poisson approximation, or the upstream constant-coverage theorem. That theorem's condition L≥q^(1/m) is not needed here.

[SqDHSparseTuplePairs.lean](../lean/SqDHSparseTuplePairs.lean) proves the
`q^(m+d−2)` count by an explicit injective restriction map, and proves the
one-difference class empty. Its theorems apply to any finite additive
commutative group. The subsequent combination with random slot membership
probabilities remains a separate mathematical argument.

## Explicit good-seed hypotheses

Assume

    L ≥ 32m³,       μ C_L ≤ 1/32.

Chebyshev and a union bound give

    Pr[there exists i with ||F_i|−L|>L/(2m)] ≤ 4m³/L ≤ 1/8.

On the complementary event,

    product_i |F_i| ≥ L^m(1−1/(2m))^m ≥ L^m/2,
    F := sum_i |F_i| ≤ (m+1/2)L ≤ 2mL.

Markov gives Pr[K>L^m/4]≤4μ C_L≤1/8. Thus at least 3/4 of seeds satisfy both bounds and K≤L^m/4.

For an integer z≥0, 1[z=1]≥z−z(z−1). Hence the number U of uniquely decomposable targets satisfies

    U ≥ sum_R Z_R−K
      = product_i |F_i|−K
      ≥ L^m/4.

Every such good seed therefore has unique-target density at least μ/4 and at most 2mL slot-labelled factor columns. Good seeds are an analysis event; the algorithm does not receive or compute a certificate identifying them.

[SqDHSparseSeedBounds.lean](../lean/SqDHSparseSeedBounds.lean) checks this
finite concentration step from explicit aggregate variance and collision
mean bounds. It proves at least three quarters of seeds are good, the
balanced product and sum inequalities, and the singleton count from mass
and collisions. The affine-hash distribution and tuple-pair probabilities
have not yet been composed into those moment inputs in a single Lean proof.

## One contraction per target

Use the parsimonious network for the full ordered point-tuple representation, with B=mℓ visible bits. The strengthened composition uses the actual parsimonious point-addition and affine-membership gadgets and is checked in the [local source slice](../upstream/README.md). It does not identify a merely existential `HasEncoding` network with a parsimonious one. [Point-addition source](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/EC/PointAdd.lean), [upstream decomposition construction](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Master/DecompNetwork.lean).

Assign each visible bit w_j to one incident vertex and multiply that vertex entry by 1+2^j w_j V. Contract the same network over

    (Z/2^(B+1) Z)[V]/(V²).

Its coefficients are congruent to c0=Z_R and c1=sum of the encoded witness words. Since Z_R≤2^B, c0 always lifts exactly. Reject every count except c0=1. In that case c1 is the unique word w<2^B and also lifts exactly. Decode and verify it. Wrapped first moments on rejected targets are irrelevant.

[WeightedReadout.lean](../upstream/bochum-port/ECDLog/BTN/WeightedReadout.lean)
now checks this interface on an actual parsimonious network: bit ownership,
unchanged local dependence, reindexing the contraction by witness words,
exact count lifting, and membership of the decoded singleton word. It
proves finite algebra; entry evaluation time and the cost of computing the
contraction remain separate obligations.

Combining the weights at existing vertices adds no wires, ports or degree. Their entries are polynomial-time computable. The external theorem explicitly permits this input ring, with precision and truncation length charged. Let T=T(q,m) denote a uniform, fully charged time bound for the chosen weighted contractor on these O(mb)-edge networks, including its setup and local evaluation. The external theorem supplies an ordinary algorithm; the cost model does not treat it as a free oracle. There is no locally executed contraction engine here. [Weighted contraction theorem](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex).

## Bounded trials and dependency recovery

Set

    N=floor(2mL)+1,       M=ceil(8N/μ).

For analysis, regard M independent uniform scalar-label pairs (u,v) as presampled; the algorithm generates them on demand, forms R=[u]G0+[v]P, and keeps only uniquely decomposable targets. Stop after N accepted relations; otherwise restart with a fresh seed. On a good seed the expected accepted count among all M trials is at least 2N. Its variance is at most its mean, so the probability of fewer than N successes is at most 2/N.

The actual occurring columns need not be known in advance. If the seed is good, their number is at most F≤2mL<N, so N accepted rows have a nontrivial left dependency. A bounded trial may reject an observed column count that reaches N; this never rejects a good seed's completed batch.

Acceptance, tuple recovery, row order and stopping inspect only the seed and target, not its scalar labels. Conditional on the targets, the selected v labels remain independent and uniform. The local singular-moment recovery bound, with independent preconditioning/projection randomness, is therefore at least 1−2N/q. When 2N<q, the complete trial success probability is at least

    (3/4)(1−2/N)(1−2N/q).

All outputs are verified, and fresh seeds/batches are used after bounded failures. This avoids claiming finite expected time by repeatedly changing preconditioners on a fixed batch with an unlucky label vector. [Local sparse singular recovery and its hypotheses](singular-moment-recovery.md).

## Charged cost and the fixed-arity balance

The target cap is O(N/μ)=O(mq/L^(m−1)). Each row contains m slot occurrences. Applying the relation matrix and its transpose costs O(mN), and O(N) scalar Krylov steps therefore cost O(mN²)=O(m³L²) field operations. Relation storage, recurrence recovery and verification are polynomial overhead of no larger leading order, with field-bit costs included separately.

With success probability bounded away from zero, the expected cost is

    O(mqT/L^(m−1) + m³L²),

plus public setup and the polynomial bit factors for field arithmetic, point operations, coefficient preparation and integer/rational parameter calculations. T must dominate or explicitly include the per-target polynomial work. Large contractor setup is not amortized away unless it is actually reused and charged once.

Balancing the two displayed terms gives L of order (qT/m²)^(1/(m+1)) for fixed m. Differentiating that simplified model places the additional factor (m−1)/2 inside L^(m+1). Actual contractor constants and the good-seed constraints must be respected before using this as a finite-size optimum.

For every fixed m, T=q^o(1) yields

    L=q^(1/(m+1)+o(1)),
    total time=q^(2/(m+1)+o(1)).

The required inequalities L≥32m³, μ C_L≤1/32 and 2N<q then hold for sufficiently large q. A simpler fully computable choice avoids estimating T: choose τ as the least integer t satisfying q^m t^(m+1)≥h^(m+1). Then q^(1/(m+1))≤L<q^(1/(m+1))+1, and the same fixed-m exponent follows. Binary search computes this threshold in polynomial bit time.

This improves the arity-specific sparse-recovery accounting from 2/m to 2/(m+1). It does not improve the infimum over all fixed arities. For growing m the contractor's m-dependence, the rarity condition and all constants must be optimized together; the fixed-m calculation does not establish a new growing-m subexponential rate or a useful 256-bit crossover.

Finally, the unique-target lower bound sums over the entire ambient group. It cannot automatically be applied when [u]G0+[v]P ranges only over a proper subgroup of a larger curve group. The prime-order ambient assumption here resolves that issue; extending the construction to another target distribution requires a separate argument.
