# One contraction for bounded decomposition fibers

This gives a cost-aware alternative to adding a separate isolation hash. It uses the affine slot bases already present in the Bochum reduction and rejects targets with too many decompositions. A single weighted contraction both counts the decompositions and recovers them when there are one or two. The weights change no wires, ports or vertex degrees. The contraction engine remains external, and this note does not establish a finite-size speedup for its implementation.

The generic counting and quadratic-recovery identities are Lean-checked.
The stronger parsimonious arithmetic/curve network and its Boolean count
identity now pass Lean in the [checked source slice](../upstream/README.md).
The second-moment weighted-entry transformation used for two witnesses,
contraction runtime and seed/target probability composition remain written
mathematics. The singleton variant now has a checked actual-network
transformation and decoder in
[WeightedReadout.lean](../upstream/bochum-port/ECDLog/BTN/WeightedReadout.lean).

## The weighted contraction and exact recovery

Suppose a Boolean network parsimoniously represents a set W of B-bit witness words, B≥1: every word has exactly one satisfying full edge assignment. Let M=|W|. Assign each visible bit w_j to one incident vertex, and multiply that vertex's Boolean entry by

    (1+V)^(2^j w_j) mod V^3.

Each bit is assigned exactly once. Several factors assigned to one vertex combine as (1+V)^e, where e is the sum of their bit contributions. Its three coefficients are 1, e and binom(e,2), computable with polynomially many bit operations on O(B)-bit integers. This requires neither extra ports nor an explicit truth table.

Contract over

    (Z/2^(2B+1) Z)[V]/(V^3).

The result has coefficients congruent to

    c0 = M,
    c1 = sum_(w in W) w,
    c2 = sum_(w in W) binom(w,2).

The constant coefficient always decodes exactly, since M≤2^B<2^(2B+1). If M=0 or M>2, reject the target immediately; the other coefficients may wrap in the rejected case and are not used. If M≤2, then c1<2^(B+1) and c2<2^(2B), so their least nonnegative residues are their exact integer values.

For M=1 the witness is c1. For M=2 put

    Δ = 4c2+2c1−c1².

Writing the two distinct words as u,v gives Δ=(u−v)². An exact integer square root therefore recovers

    {u,v} = {(c1−sqrt(Δ))/2, (c1+sqrt(Δ))/2}.

Both divisions are ordinary exact integer divisions. Decode the smaller word, or both words, and verify the original relation. This uses one contraction, polynomial integer arithmetic and verification. It requires no finite-field identification, modular division by 2, integer factorization or isolation oracle.

If the original encoding is not parsimonious, the same algebra can enumerate full edge assignments by weighting all original edge bits. However, the low-count guarantee below concerns point tuples, so that fallback alone does not justify this particular probability analysis.

## Why bounded fibers occur in the existing reduction

Let the ambient group have known order n, injective ℓ-bit point representation, and m≥2 slots. Choose the existing hash prime h with 2^ℓ≤h<2^(ℓ+1), independent affine-permutation seeds for the slots, and assume

    X=n^(1/m) ≥ 10m.

Take τ=ceil(hX/n) and L=nτ/h. The threshold is computable without an oracle for real roots: τ is the least nonnegative integer t satisfying

    n^(m−1) t^m ≥ h^m.

Binary search on 0≤t≤h uses polynomial bit complexity in m and log h. The equivalent regime test is n≥(10m)^m. Prime construction, sampling and arithmetic are charged as in the original reduction.

Because n≤h, rounding gives X≤L<X+1. For every fixed target R, let Z_R be the number of ordered slot decompositions. The upstream coverage proof and its exact first-moment calculation give

    Pr_seed(Z_R>0) ≥ 2/5,
    E_seed Z_R = L^m/n.

There are exactly n^(m−1) unrestricted ordered tuples summing to R; each passes the independently seeded slot tests with probability (τ/h)^m. Moreover

    E Z_R < (1+1/X)^m
           ≤ (1+1/(10m))^m
           ≤ sum_(k≥0) (1/10)^k = 10/9.

The last inequality follows by expanding the binomial and using binom(m,k)/m^k≤1. Since Z_R>2 implies Z_R≥3,

    Pr_seed(1≤Z_R≤2)
      ≥ Pr_seed(Z_R>0) − E Z_R/3
      ≥ 4/135.

This is a finite first-moment bound, not a Poisson or random-grid assumption. [Exact coverage and first-moment source](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Master/Coverage.lean), [threshold and rounding bounds](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Master/Algorithm.lean).

## Keep the original factor-column cap

Let F be the total number of slot-labelled factor points. Each slot has expected size L. Distinct-point membership indicators within a slot have joint probability τ(τ−1)/(h(h−1))≤(τ/h)²; their covariance is nonpositive. Seeds for distinct slots are independent. Hence

    E F=mL,       Var F≤mL,
    Pr(F>10mL)≤1/(81mL)≤1/3240.

The last step uses L≥10m and m≥2. These variance bounds are a new elementary consequence of the upstream exact hash-pair identities. [Single and pair membership counts](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Master/Basic.lean).

For a fixed seed let g be the fraction of allowed targets with 1≤Z_R≤2. Targets may be uniform over the base point's cyclic subgroup: the previous bounds hold for each individual R. Averaging gives E g≥4/135, so

    Pr(g≥2/135)≥2/133.

Consequently at least 2/133−1/3240>1/68 of seeds have both g≥2/135 and F≤10mL. This is an analysis of ordinary sampled seeds, not a test or oracle for identifying good ones.

Set K0=floor(10mL)+1 as in the original reduction. On such a good seed, 135K0 independent uniform target attempts have at least 2K0 expected accepted targets. Their count has variance at most its mean, so the probability of collecting fewer than K0 relations is at most 2/K0. Here K0≥401, in particular the collection succeeds with probability at least 1/2. Thus the seed-and-collection stage succeeds with probability at least 1/136 per bounded trial, before the separate dependency/extraction stage. Repeat fresh trials and verify outputs. Only occurring factor points are stored; F itself need not be enumerated.

Count rejection and deterministic selection of the smaller recovered word inspect only the seed and target, not its scalar labels. They therefore preserve the target-only conditioning used by the local dependency recovery argument.

## Compose with squared-point recovery

For this finite-field wrapper, restrict the ambient group to the order-q
subgroup generated by G. Put N=K0 and collect N accepted labelled rows.
Reject a batch if its observed number f of distinct slot-labelled columns
is at least N. This optional guard never rejects a good seed and makes
the required rank-deficiency hypothesis explicit. It does not enumerate
the factor bases.

The [singular-moment recovery](singular-moment-recovery.md) applies to any
f<N: rank(C)<N and nnz(C)≤mN. Conditional on the target-only selection,
the labels remain uniform, so recovery succeeds with probability at least
1−2N/q. The combined bounded trial therefore succeeds with probability
at least

    (1/136)(1−2N/q).

Keep q≥4N as a separate condition; the low-fiber threshold alone does
not imply it for m=2. Under that condition the combined success probability
is at least 1/272. Refresh seeds and relation labels after a failed trial.
Every accepted scalar is verified against P before returning its multiple
of P, hence every returned squared point is correct.

Let A_seed cover seed preparation, D_target cover label sampling, target
formation, network preparation, integer decoding and relation verification,
and T_weight cover the actual weighted contraction. A per-trial cost bound is

    A_seed + 135N (T_weight(S,2B+1,3) + D_target)
      + R_sparse(N,m,q),

where R_sparse uses O(mN²) field operations, with bit arithmetic, sparse
record access and the final point check charged in the chosen machine model.
Expected total work is at most common setup plus 272 times this per-trial
bound. If setup/sampling costs are expected bounds, the same statement is
an expected-cost composition over fresh independent trials, not a worst-case
time cap. Common contraction-program or table construction is included in
common setup. With N=Θ(mL), recovery is O(m³L²) field operations.

The original O(mb)-wire network and the published subexponential exponent
are retained. The change removes the B+1 prefix-search calls, while changing
ring precision, local arithmetic and sampling constants. It therefore needs
an actual contractor cost comparison before being called faster at any
specified curve size. For an ambient group with cofactor, this finite-field
dependency calculation must be replaced or separately justified.

## Checked parsimony for the chosen network

The existing master decomposition theorem asserts only `HasEncoding`. It is not enough to cite that theorem as if its exact noncomputably chosen network were parsimonious.

For elliptic curves, the necessary stronger network follows from explicit source ingredients. `EC.sumLang_hasParsimoniousEncoding` already gives an O((m+1)(b+1))-edge sum network. `holds_sumGadgets_iff` and `sumGadgets_det` identify each internal partial sum with its uniquely determined value. Fixing the final sum to R preserves uniqueness. [Point sum and uniqueness theorems](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/EC/PointAdd.lean).

The hash proof uses parsimonious modular arithmetic, comparison and constant gadgets, then deliberately drops parsimony with `.hasEncoding`. Strengthen that composition by observing that all five canonical words are determined by the visible input: the input, α, β, α·input mod h and its sum with β mod h. Apply `Gadget.hasParsimoniousEncoding_lang`, then compose the m slot tests with the point-sum network. This yields the same O(mb) edge and O(b^(3/4)) degree bounds. The new composition now checks locally in `decompLang_hasParsimoniousEncoding` and its multigraph/EC specializations. It does not assert that the original weakly chosen `Master.decompEncoding` was already parsimonious. [Hash construction](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Master/DecompNetwork.lean), [parsimonious composition interface](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/BTN/Gadget.lean).

Use the full ordered point-tuple representation, including sign/identity information, as the B=mℓ visible bits. Do not silently substitute unordered x-coordinate tuples. Independent slot bases matter: identical factor bases can force m! permutation multiplicities, so the K=2 guarantee does not transfer automatically to a same-base construction.

## Cost interface and larger cutoffs

The external Boolean contraction theorem explicitly accepts entries in `(Z/2^P)[V]/V^ell`, with P and ell linear in the network size. Here P=2B+1 and ell=3. Any bipartite conversion required by the original network remains charged; the weighting introduces none. Vertex descriptions remain polynomial and their new arithmetic is polynomial-time. [Exact weighted-input theorem](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex).

For an original S-edge parsimonious network, write T_weight(S,2B+1,3) for its fully charged contraction implementation. Each target attempt now costs

    T_weight(S,2B+1,3) + polynomial(B) + verification,

with no extra hash wires. Compare this explicitly against the old B+1 prefix calls; different precision and ring length may change the contraction engine's constants. Under one common weighted-contraction bound, the new wrapper uses one contraction per target instead of B+1, while target rejection changes the sampling constants. The asymptotic decomposition exponent is unchanged. No concrete 256-bit timing claim follows.

For a fixed cutoff K>2, use ell=K+1. One contraction yields c_k=sum_w binom(w,k). Its constant coefficient counts all words; reject counts outside 1..K. Precision P=KB+ceil(log₂K)+1 suffices for exact accepted coefficients and the global count. Convert accepted binomial moments to power sums using Stirling numbers, then use Newton identities over the integers and factor the resulting monic polynomial. Degree and coefficient length are bounded by K and O(KB+K), so this is polynomial bit work for fixed K. Polynomial-time rational factorization is available if needed, but the K=2 variant avoids it entirely. [Original integer-polynomial factorization result](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1982f/art.pdf).

The low-fiber probability is at least 2/5−10/(9(K+1)). K=20 permits the simpler conservative bound 3/10 used in the initial audit. Larger K improves sampling density at the cost of ring length, coefficient precision and recovery work; it should be chosen using the actual contractor's costs.

## Checked local interface

[SqDHBoundedWitnesses.lean](../lean/SqDHBoundedWitnesses.lean) checks:

- finite coverage after discarding large fibers, including the 4/135
  consequence of the stated first-moment and nonempty-coverage bounds;
- the product of local weights and its binomial-moment coefficients;
- coefficient precision bounds, both for a general fixed cutoff and the
  sharper two-witness precision;
- the discriminant identity and integer-square-root recovery;
- `decodeResidues`, an actual decoder from the three modular coefficients.
  For a set of B-bit words, B≥1, it returns exactly that set when its size
  is at most two, and the empty set when its size is greater than two.
  The proof checks the constant coefficient globally and the other
  coefficients only after the count test, so rejected fibers may wrap.

These proofs pass without `sorry`; the audited theorems use only the
standard Lean axioms. The concrete weighted contraction-to-coefficient interface, seed variance,
adaptive batch composition and runtime bounds have not been integrated
with the now-checked parsimonious encoding into one Lean theorem.
