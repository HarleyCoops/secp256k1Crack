# Recovering a witness with a constant expected number of contractions

For the independently hashed slot-base construction, the newer
[bounded-fiber method](bounded-fiber-extraction.md) avoids the additional
isolation network: reject large fibers and recover one or two witnesses
in one weighted contraction. Its coverage proof uses that particular
decomposition distribution. The method below remains a distribution-free
alternative for arbitrary nonempty witness sets.

This is a proposed improvement to the search-from-counting interface, not a new bound on the contraction engine itself. Let W be the set of satisfying full edge assignments of an S-edge Boolean network, and take B=S≥1. Then W is a set of B-bit words with no multiplicities, even when several assignments encode the same desired mathematical witness. Recovering a full assignment and projecting its designated interface recovers a valid witness. If the original network is parsimonious on a smaller B-bit interface, that interface may be used instead. All preprocessing, hash computation, extra wires, coefficient precision and output verification are charged. No favorable distribution of W is assumed.

## The external theorem permits the required weights

OpenAI's Boolean tensor-contraction theorem explicitly permits entries in

    (Z/2^P Z)[V]/(V^ell),       1≤P,ell≤C s,

for bipartite networks with O(s) wires, polynomially many vertices, maximum degree at most ceil(s^(9/10)), and the stated bounded entry-evaluation routines. It gives deterministic contraction in polynomial(description length + s) times 2^O(s/√log s), with polynomial space. Thus ell=2 is an allowed input ring, not an extrapolation from an internal proof device. Subdividing edges with binary equality tensors makes a general network bipartite, doubles the edge count and preserves the contraction by unique extension; that conversion is charged. [Exact theorem interface and subdivision construction](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex).

When using a smaller interface, its encoding must be parsimonious: one satisfying internal assignment per interface word. Hashing all original edge bits avoids this assumption. In either version, the newly added hash gadget must extend each retained original assignment uniquely. The exact source theorems below supply that property. The Bochum contraction solver structure only specifies a Boolean decision interface; using the weighted ring requires the broader OpenAI theorem directly, not merely that Lean solver interface. [Encoding and formalization scope](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/README.md).

## Exact isolation with a public affine hash

First contract the original Boolean network to obtain M=|W|. If M=0, return no witness. Otherwise choose a prime H with

    2^(B+2) ≤ H < 2^(B+3),

and put t=floor(H/(2M)). Sample independent uniform α∈F_H^× and β∈F_H. Retain the witness word w, interpreted as an integer in [0,2^B), exactly when

    (αw+β mod H) < t.

Since M≤2^B, H/(2M)≥2. Hence

    H/(4M) ≤ t ≤ H/(2M),
    1/4 ≤ μ := Mt/H ≤ 1/2.

Each word is retained with probability t/H. For distinct words, their images under an affine permutation are uniform distinct field elements, so their joint retention probability is

    t(t−1)/(H(H−1)) ≤ (t/H)².

Let X count retained witnesses. Then E[X]=μ and E[X(X−1)]≤μ². The pointwise inequality 1[X=1]≥X−X(X−1) gives

    Pr[X=1] ≥ μ−μ² ≥ 3/16.

This holds for every nonempty witness set. It uses no random-grid Poisson hypothesis, no assumed uniqueness and no supplied isolation oracle.

Prime generation, primality certification and uniform sampling belong in the setup cost. Standard randomized prime generation with deterministic primality testing has polynomial expected bit cost here; alternatively an explicitly supplied prime must have its construction charged. All hash parameters have O(B) bits.

## Decode the isolated word by one dual-number contraction

For witness bit w_j attach the weight

    1 + (2^j w_j)V.

Modulo V² their product is exactly

    product_j (1+(2^j w_j)V) = 1+wV.

Contract the network including the hash filter and these weights over (Z/2^(2B+1) Z)[V]/(V²). Its two coefficients are

    Z_0 = X,          Z_1 = sum of the retained witness words.

Both are nonnegative integers below 2^(2B+1), so their least nonnegative residues recover them exactly. If Z_0=1, Z_1 is the unique witness. Decode it and verify the original relation. Otherwise resample the hash. The expected number of weighted calls is at most 16/3; N attempts fail with probability at most (13/16)^N. Together with the initial count, this replaces B+1 prefix-decision calls by at most 19/3 count/weighted calls in expectation.

No division by a permutation multiplicity is used, and no coefficient from F_p is silently identified with a residue modulo a power of two. The weights and recovered word are ordinary nonnegative integers.

## Network and cost accounting

The hash gadget uses d=B+3 bits and canonical residues

    u = αw mod H,       v = u+β mod H,       v<t.

For fixed w, α, β, the values u and v are unique in [0,H). Modular multiplication and addition have parsimonious encodings by `ModArith.mul_hasParsimoniousEncoding` and `ModArith.add_hasParsimoniousEncoding`; comparison with t uses `ltConst_hasParsimoniousEncoding`. The modular languages enforce canonical residues, so no extra quotient or residue choices remain. [Exact modular and comparison statements](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Encodings/ModArith.lean).

`Gadget.hasParsimoniousEncoding_lang` composes these gadgets with an explicit hypothesis that their hidden global words are determined by the visible word. Here that hypothesis follows in order from u=αw mod H and v=u+β mod H. Public constants, zero-padding and equality copies also have unique extensions. The resulting accepted language is exactly the affine hash inequality, with one full extension per retained original assignment. [Exact composition statement](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/BTN/Gadget.lean), [copy and comparison gadgets](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/ECDLog/Encodings/Words.lean).

This composition gives O(B) added wires and maximum hash-gadget degree O(B^(3/4)). Copying each original bit to its weight via bounded-degree equality vertices adds at most O(B) further wires. Alternatively assign each weight to one incident original vertex and multiply it into that vertex's entry; this introduces no new weight wires or ports. The seed description, weight preparation and new local evaluations have polynomial size and cost in B. This is a network encoding bound, not a claim that an ordinary binary multiplication circuit has O(B) gates. The cited Lean sources prove relation validity, uniqueness and size, but do not formalize local-predicate time; that part follows from the described arithmetic construction on paper and remains in the charged cost.

For an original S-wire network, the weighted version before any required bipartite subdivision has S'=S+O(B) wires, precision P=2B+1 and ring length ell=2. In the general full-assignment version B=S, so the hash overhead is O(S). When S≥B, precision is linear in network size; maximum-degree admissibility still has to be checked with the actual gadget constants and size threshold. Let S' in the cost expression include any subdivision.

Write C_count and C_weight for fully charged implementations, including setup and local entry evaluation. The new expected cost is bounded by

    C_count(S,B+1,1) + (16/3) C_weight(S',2B+1,2)
      + polynomial(B) + output verification.

This is a real improvement only when that expression is below the cost of the old prefix calls. An O(B)-wire increase can outweigh a factor-B saving for an exponential contraction routine. The universal asymptotic theorem alone does not establish a finite-size speedup, and no 256-bit estimate is claimed.

For a structured m-term elliptic-curve decomposition, this supplies an ordinary verified witness once its count network is available. For a direct DLP witness a, the final squared point is [a]P. It does not remove the radix-window boundary obstruction documented in the literature review.

[SqDHIsolatedWitness.lean](../lean/SqDHIsolatedWitness.lean) checks the
singleton lower bound from first and factorial-second moments, the 3/16
probability consequence, the mean interval for t=floor(H/(2M)), and the
square-zero product/sum identities including actual dual-number
coordinates. The file checks without `sorry`; its audited theorems use
only the standard Lean axioms. The affine-hash counting identities,
modular non-overflow bounds, network composition and full bit-cost
argument remain written mathematics. In particular these local checks
do not establish a total-time speedup.
