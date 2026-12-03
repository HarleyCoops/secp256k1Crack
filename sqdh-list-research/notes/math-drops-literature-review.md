# OpenAI math releases and subexponential discrete logarithms

Reviewed 2026-12-03. Target: compute [a²]G from P=[a]G, with all work for one fresh input charged. This review distinguishes the released theorem statements, their stated Lean scope, and deductions for our construction. It does not claim an independent rebuild of the upstream projects or a practical 256-bit attack.

The relevant OpenAI catalog entries are **378**, the October 25 ETH paper, and **379**, the November 24 Euclidean tensor geometry family. The tensor result is broader than the Boolean contraction theorem used in the ETH paper; these are different tools. [Official catalog](https://github.com/openai/math/blob/main/overview.tex).

## 1. ETH falsity: the useful ingredient is a contraction algorithm

The October paper gives exact deterministic #k-SAT algorithms, for fixed k. Its written bound is polynomial(input size) times 2^O(n log log n / √log n), improving to 2^O(n / √log n) at fixed clause density. The official Lean scope instead reports 2^O(n(log log n)² / √log n), with polynomial visited-tape space. Both are subexponential in the variable count. The Comparator statement describes one ordinary finite multitape machine, not a supplied SAT oracle. [Paper source](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-reduction.tex), [formalization scope](https://github.com/openai/math/blob/main/lean/docs/378.md), [Comparator statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SubexponentialSAT.lean).

The transferable theorem contracts Boolean networks with O(s) wires, degree at most s^(9/10), bounded precision, and explicitly bounded entry-evaluation cost in time 2^O(s/√log s), times a polynomial description-length factor. Recursive Cauchy–Hermite interpolation and two-adic mode truncation supply the saving. A small description alone is insufficient: wire count, vertex degree, precision and entry evaluation all matter.

There is a concrete schedule obstacle. With λ=ceil(log₂s), the construction sets u_d=floor(2^(-17)λ/2^d) and uses a sufficiently-large-size regime satisfying u_d≥λ^(4/5); smaller inputs use direct summation. Already u₀≥1 requires λ≥2^17. Combining the stronger displayed condition with u₀≤2^(-17)λ gives the necessary bound λ≥2^85. This last number is our arithmetic deduction, not a sufficient crossover theorem. Directly substituting a small curve network into the asymptotic notation therefore supplies no speed estimate. [Schedule and base case](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex).

## 2. Euclidean tensor geometry: useful for pricing and arithmetic, not a free join

The November 24 tensor paper assigns spectral prices to placed tensors over every field: a shared bit costs normalized mean width, and independent wires add their geometric costs. It is principally a comparison and lower-bound framework. The accompanying papers report matrix multiplication exponent 9/4 over every field, Fourier logarithmic exponent 1/2, and integer multiplication time n(log n)^(1/2+o(1)). [Tensor theorem](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex), [family scope](https://github.com/openai/math/blob/main/lean/docs/379.md).

The formalization distinguishes finite-dimensional price results from the unformalized infinite-dimensional extension. Its matrix model requires formal polynomial identities, including over finite fields. Those restrictions matter when comparing it with our finite-grid coefficient tests or a single numerical curve input. These lower bounds do not automatically constrain every coordinate-based SqDH algorithm.

For our recovery stage, replacing dense cubic algebra by an f^(9/4+o(1)) solver would still lose to our existing f² sparse method. Faster polynomial multiplication can improve recurrence discovery and bit-operation factors, but it does not remove the f sparse matrix-vector applications producing the moments. A Fourier circuit also needs actual input values and the proper roots of unity; it does not provide missing factor logs or an authentic coefficient syndrome.

Weak ETH used in the integer-multiplication lower bound is not the ETH just refuted: it excludes 2^O(n^(1−η)) SAT algorithms for fixed η>0. The near-linear-exponent SAT bounds above do not contradict that weaker assumption.

## 3. Recent elliptic-curve algorithms: genuine asymptotic routes

### Akshima–Bacho–Huang–Kiltz–Nishaburi–Nooripoor–Tittelbach–Wiedijk

The Bochum paper gives the OpenAI-contraction route to a Las Vegas ECDLP algorithm. Its master reduction uses affine-hashed factor bases and a small Boolean encoding of group operations. Taking b=ceil(log₂p) and m on the scale (log b)^(1/4) yields the reported expected bound 2^O(b/(log b)^(1/4)). The important compression is an O(mb)-wire decomposition network, rather than the Θ(b²) wires of a directly unrolled scalar-multiplication computation. [Author repository and paper](https://github.com/bochum-crypto/subexponential-ecdl/blob/main/subexponential-ecdl.pdf).

The current Lean documentation references the November 30 version, while the inspected PDF is Version 1.0, December 2. The [pinned source audit](bochum-subexponential-audit.md) records that mismatch. The development formalizes correctness, finite success counts, actual Mathlib elliptic-curve points, network edge/degree bounds, and solver-query counts. It expressly does **not** formalize runtime, network-description length or vertex-predicate evaluation cost. Its contraction solver is an argument; encodings and algorithm are noncomputable specifications. Thus this is substantial formal verification of the reduction, not a locally executable or fully time-certified contraction engine. [Precise scope and master theorem](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/README.md).

### Kaarel Kaarelson

The already-audited fixed-arity construction gives p^(2/m+o(1)) for every fixed m, hence an exponent below 1/2 at m≥5. The original decomposition-search theorem includes its finite Turing machine and counting engine. Its whole ECDLP theorem has additional paper-level ingredients. The reviewed current main commit is the same d1deb5abe008e981206ed58cbd83012b6afc3740 already used in this directory, dated November 2. [Pinned author README](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/README.md).

**Attribution correction:** our q^(2/m+o(1)) sparse construction matches an exponent already stated upstream. It improves our earlier dense reconstruction, not the best exponent in that paper. Our finite certificate and local proof package should be described separately.

The [concrete engine audit](concrete-engine-cost-audit.md) remains relevant: the literal certified machine has a huge compiled short-input table. An asymptotic square-root-barrier break and an unusable concrete crossover can both be true.

### Liu–Zhang–Ren, November 23

This separate paper states a uniform deterministic DLP algorithm for prime-order elliptic curves and prime multiplicative fields, conditional on OpenAI's actual Appendix-D contraction construction. Its time is 2^O(b/√log log b), with space 2^O(b/(log b)^(1/4)). Its new ingredients are deterministic factor-base selection and contraction that preserves lookup boundaries. [Theorem 1.1 and §§4–5](https://opencryptology.org/2026/3020.pdf).

The boundary construction is especially relevant to coefficient readouts: it first partially contracts the low-degree arithmetic core, retaining Θ(b) lookup wires, then evaluates the remaining tensor entries on demand. It does not tabulate their entire truth tables. The paper's small-size branch still uses direct summation, and its constants do not establish a 256-bit improvement. It reports a Prove2Me Lean check; that report has not been independently replayed or its exact statement audited here.

## 4. What to transfer next

1. **Use the explicit network interface, not “ETH is false” as a black box.** A direct verifier for [a]G=P has too many wires under the obvious compilation. The short-decomposition and partial-contraction constructions explain how the published algorithms avoid that problem.
2. **Audit boundary-preserving contraction against our coefficient readout.** Give the concrete graph, boundary size, local entry routines, precision and total bit cost. Maintaining the low-degree core while charging high-arity lookups is more relevant than another exact coefficient identity without an evaluator.
3. **For a restricted pair-sum join, encode membership and output recovery too.** A theorem counting one low-degree network is not automatically an output-sensitive algorithm listing every pair with P+Q in a bucket. Materializing all pairs or expensive table membership can erase the gain.
4. **Try new finite-size schedules only with complete costs.** The most consequential improvement would be a replacement contraction whose setup, entry evaluation and recursive overhead are bounded at the sizes we care about. Neither the old compiled lookup nor the literal October schedule supplies that bound.

Every accepted DLP method immediately computes the requested squared point by returning [a]P after verifying [a]G=P. No extra SqDH oracle is needed. The literature therefore changes the asymptotic research baseline; it does not yet identify a practical fastest method at 256 bits.

## 5. Audit of a direct radix-window shortcut

A tempting direct construction splits the b-bit scalar into m=b/ℓ digits,
precomputes each table {[d·2^(jℓ)]G}, and constrains their sum to P.
Table generation costs about m·2^ℓ, and the addition core has O(mb)
wires. This avoids factor-log recovery if the resulting contraction is
cheap, but the boundary cost is decisive.

Ren's Theorem 4.3 uses lookup tensors with O(b/m) address ports each;
their total boundary is Θ(b). A digit-to-point lookup is instead the
graph predicate T_j(d,Q)=1{Q=[d·2^(jℓ)]G}, with ℓ digit bits plus Θ(b)
coordinate bits. Its degree is Θ(b), and all lookups expose Θ(mb)
boundary bits. Cheap table entry evaluation does not remove these ports.
[Construction (4.7) and Theorem 4.3](https://opencryptology.org/2026/3020.pdf#page=15).

Even granting the analogous arithmetic-core expansion, applying the
degree-sensitive residual bound gives scale 2^O(mb/√log m), not
2^O(mb/√log(mb)). It therefore does not justify the tempting balance
ℓ≈b/(log b)^(1/4) as a subexponential algorithm by itself.
[Lemma 5.2 and residual analysis](https://opencryptology.org/2026/3020.pdf#page=20).

The specific missing extension would compress each window's coordinate
bundle to its address while preserving a distributed low-degree
factorization. Substitution into a single global sum-check tensor leaves
a high-degree vertex; duplicating address wires can restore the large
boundary. This audit does not rule out such an extension, but it prevents
claiming it as a consequence of the present theorem.
