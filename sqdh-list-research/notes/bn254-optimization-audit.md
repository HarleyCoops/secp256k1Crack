# BN254: squared-point recovery audit

Audit date: 2026-12-03. Target: given a generator `G` and `P=[a]G`, return
`[a²]G`. This is not doubling, coordinate squaring, or squaring a field element.
No elliptic-curve experiment, attack, or benchmark was run for this audit.

## Main finding

For Ethereum BN254 there is an ordinary, public reduction worth prioritizing:

\[
P\in G_1\ \longmapsto\ t=e(P,Q)=g^a\in G_T,
\qquad g=e(G,Q),\qquad
a=\log_g(t),\qquad S=[a]P.
\]

Here `Q` is a fixed public nonzero point in `G2`, not a point carrying the
unknown scalar. The output is `S=[a²]G`. The reduction requires a finite-field
DLP algorithm, not a square-DH oracle or an efficient map from `G1` to `G2`.
Its correctness is exact; its interesting NFS running-time estimates remain
heuristic. This gives BN254 a substantive advantage over a curve without a
small embedding degree when the objective is to compute the squared point.

The strongest presently supported recommendation is **pairing transfer plus
special tower NFS, with all setup and individual-log work explicitly charged**.
The literature provides parameter-specific models below generic square-root
search, but this audit establishes neither a practical attack nor an optimal
algorithm for this fixed curve.

## 1. Which BN254?

The default here is Ethereum `alt_bn128`, also called `BN_SNARK1` in some
libraries. Names such as BN254 also cover distinct seeds and primes.

```text
u = 4965661367192848881 = 0x44e992b44a6909f1
p = 21888242871839275222246405745257275088696311157297823662689037894645226208583
r = 21888242871839275222246405745257275088548364400416034343698204186575808495617
```

`p` is the coordinate-field prime; `r` is the scalar/subgroup prime. Ethereum
defines `G1` on `y²=x³+3` over `Fp`, with generator `(1,2)`. Its `G2` is the
order-`r` subgroup of `y²=x³+3/(9+i)` over `Fp²`, where `i²=-1`; an explicit
public generator is specified. The pairing is nondegenerate. The Ethereum
precompile exposes a pairing-product equality check, not an encoded `GT`
element; full pairing evaluation is nevertheless public off-chain arithmetic.
[EIP-196](https://eips.ethereum.org/EIPS/eip-196),
[EIP-197](https://eips.ethereum.org/EIPS/eip-197).

Arkworks independently specifies positive `u`, cofactor `1` for `G1`, and
the following cofactor for the whole twist containing `G2`:

```text
h2 = 21888242871839275222246405745257275088844257914179612981679871602714643921549
```

[BN configuration](https://github.com/arkworks-rs/curves/blob/master/bn254/src/curves/mod.rs),
[G1](https://github.com/arkworks-rs/curves/blob/master/bn254/src/curves/g1.rs),
[G2](https://github.com/arkworks-rs/curves/blob/master/bn254/src/curves/g2.rs).
These are live implementation links, read on the audit date, rather than a
pinned implementation snapshot.

The following integer identities and modular facts were checked directly,
without executing any curve arithmetic:

\[
\begin{aligned}
p&=36u^4+36u^3+24u^2+6u+1,\\
r&=36u^4+36u^3+18u^2+6u+1,\\
h_2&=36u^4+36u^3+30u^2+6u+1.
\end{aligned}
\]

Both `p,r` have 254 bits; `p^12` has 3044 bits. We checked
`p^12=1 mod r` and `p^d != 1 mod r` for `d=1,2,3,4,6`, hence embedding
degree exactly 12. Also `r²` does not divide `p^12-1`, `v₂(r-1)=28`,
`u=1 mod 4`, `p=7 mod 8`, and `p-r=6u²`. This is arithmetic consistency
checking, not a new primality proof. Primality and the curve/group
identification are supplied by the cited specifications.

[SqDHBN254Parameters.lean](../lean/SqDHBN254Parameters.lean) checks the
quartic integer identities, modulus bounds, residues, nondivisibility by
`r²`, and exact multiplicative order 12 of `p` in `ZMod r`. Its proof of
the order does not assume primality. The identification with the field and
curve in the pairing construction still uses the cited specifications.

## 2. Exact reduction, including all group distinctions

For a nondegenerate pairing between two cyclic groups of prime order `r`,
fixing any nonidentity `Q` makes `φ_Q(X)=e(X,Q)` injective. To see this,
write `Q=[b]H` for a generator `H`. Then `b != 0 mod r`; nondegeneracy says
`e(G,H)` has order `r`, so `e(G,Q)=e(G,H)^b` also has order `r`. Thus

\[
g^d=e(P,Q)\quad\Longrightarrow\quad[d]G=P
\quad\Longrightarrow\quad[d]P=[a^2]G.
\]

One can validate a proposed logarithm by `[d]G=P` before returning `[d]P`.
This gives a verified singleton list whenever the finite-field procedure
succeeds, and an empty list on rejected attempts. Its probability of success
and expected cost come from that procedure; the wrapper does not create an
efficient list generator on its own. Handle `P=O` immediately by returning `O`.

For a `G2` input, fix a public `G1` generator and use the other pairing slot.
For a `GT` input `t=g^a`, ordinary field squaring yields `t²=g^(2a)`, not
`g^(a²)`. A DLP still supplies the latter by `t^a`.

If the input includes both `[a]G1` and `[a]G2`, pairing produces `g^(a²)`
directly. That remains an element of `GT`; converting it to `[a²]G1` is a
fixed-argument pairing inversion problem. With only `P` in `G1`, even the
same-scalar `G2` point is not given. Frobenius and ordinary endomorphisms do
not provide it on this ordinary curve: the two torsion eigenspaces must not
be conflated. The distinction between fixed-argument inversion and forward
pairing evaluation is explicit in
[Galbraith–Hess–Vercauteren (2008)](https://homes.esat.kuleuven.be/~fvercaut/papers/pairing_inversion.pdf).

NFS typically obtains virtual logarithms up to a common nonzero scale.
After descending both `g` and `t`, take `a=ℓ(t)/ℓ(g) mod r`. For this curve,
the checked fact `r² ∤ p^12-1` ensures that a nonzero logarithm homomorphism
modulo `r` on the full field multiplicative group stays nonzero on its
order-`r` subgroup. Normalization is therefore not a free, unmentioned
oracle; it is one fixed-generator descent that can be reused.

## 3. What breaking the square-root barrier means here

The generic comparison is approximately `sqrt(r)` group operations, on a
254-bit group order. An NFS operation, a field multiplication, and a curve
group operation are different units.

The small embedding degree gives a heuristic asymptotic route:

\[
L_{p^{12}}[1/3,O(1)]
=\exp\!\big(O((\log r)^{1/3}(\log\log r)^{2/3})\big)
=r^{o(1)},
\]

along a family with fixed embedding degree and comparable `log p, log r`.
This is asymptotically below `sqrt(r)`. It uses finite-field representation
and does not contradict a generic-group lower bound. The familiar favorable
special-tower constant `(32/9)^(1/3)` belongs to particular asymptotic
parameter regimes; it should not be asserted as an unconditional, uniform
fixed-quartic-family theorem or substituted into a 3044-bit size as a timing
measurement. See the original
[Kim–Barbulescu CRYPTO 2016 presentation](https://ecc2016.yasar.edu.tr/slides/ecc2016-razvan.pdf)
and the arbitrary-composite extension of
[Kim–Jeong, 2016/526](https://opencryptology.org/2016/526).

Three evidence levels must stay separate:

| Source and exact version | Audited claim | Meaning and limit |
|---|---|---|
| Barbulescu–Duquesne, journal version online 2018, J. Cryptology 2019, §6.2 | SexTNFS model `99.69` bits, seed `u=-(2^62+2^55+1)`, `(η,κ)=(6,2)` | Different seed from Ethereum; abstract operation estimate, not Ethereum runtime. |
| Aranha–El Housni–Guillevic, accepted manuscript version 3 (Oct 2023), Tables 6–7 | Explicit Ethereum seed `0x44e992b44a6909f1`: finite-field estimate `2^103`; generic curve column `127` bits | Parameter match; obtained with Guillevic–Singh software, not a completed full-size computation. |
| Botrel, 2026/2831, PDF dated Dec 2026, Dec 2 leaderboard snapshot | Conditional complete-run estimate `2^95.43` scalar ARM instructions and about `2^97.07` bytes aggregate RAM | Very recent preprint; unpriced RAM capacity/latency; not independently reproduced here. |

[Barbulescu–Duquesne](https://link.springer.com/content/pdf/10.1007/s00145-018-9280-5.pdf),
[Aranha–El Housni–Guillevic](https://pure.au.dk/ws/files/421721754/A_survey_of_elliptic_curves_for_proof_systems.pdf),
[Botrel](https://opencryptology.org/2026/2831.pdf).

Botrel retains smoothness/independence and rank hypotheses, reports an
unresolved calibration residual, and disclaims proved costs or a practical
break. Its sub-80 benchmark score uses 20,000-instruction units and a
0.39-success gate; it is not raw instruction count. Its order-six tower
automorphisms, duplicate control, and formally checked filtering identities
are worthwhile audit targets. The full artifacts and hypotheses were not
independently validated in this review.

## 4. Preprocessing cases

Let `Csetup` include field/tower construction, polynomial selection, factor
base generation, relation collection, filtering and linear algebra. Let
`D(z)` include all target initialization and recursive descent work needed
to obtain the virtual log of `z`.

| Model | Charged cost for squared-point recovery |
|---|---|
| One input; everything charged | `Csetup + D(g) + D(e(P,Q)) + pairing + verification + scalar multiplication` |
| Many inputs on this fixed curve/base | Pay `Csetup + D(g)` once; then `D(e(Pi,Q)) + pairing + verification + scalar multiplication` per input |
| Setup declared free | The second row's online cost only; explicitly exclude setup rather than call it the total attack cost |
| Full table over all scalars | `Θ(r)` preprocessing/storage can make online lookup cheap; it does not improve the one-input total |

Preprocessing is reusable for this fixed target field and chosen arithmetic
representation. Changing the generator generally needs another generator
descent, not another whole factor-base solve. No concrete `D(z)` bound for
the exact Ethereum field was established here.

An especially relevant follow-up is
[Zhu–Lv–Liu, DCC (10 Apr 2025)](https://link.springer.com/article/10.1007/s10623-025-01590-3):
the authors use two subfields to reduce the degree/norm in individual-log
initialization for extension degrees divisible by six. `12` fits that
necessary condition. Their polynomial/tower hypotheses must also be
instantiated; the accessible abstract and appendix do not establish an
Ethereum-specific speedup or a saving for the whole one-input computation.

## 5. Curve-specific optimizations and false shortcuts

1. **Exploit the special prime in polynomial selection.** The quartic BN
   expression for `p` is actual input structure for special NFS. Merely using
   a faster library pairing misses the dominant cost. Compare explicit tower
   choices and their norms, distinct relation yield, and descent cost.

2. **Compress compatible Frobenius orbits.** For any nonzero logarithm map
   `ℓ` into `Fr`, `ℓ(z^(p^j))=p^j ℓ(z)`. Factor-base elements related by a
   compatible lifted automorphism need only one unknown, with these known
   coefficients. Compatibility of the number-field automorphism with the
   residue-field map must be proved; a claimed orbit factor is not automatic.
   This is independent of the unavailable `G1→G2` transport.

3. **Use GLV/GLS where they actually apply.** The `j=0` automorphism
   `ψ(x,y)=(βx,y)` acts as a known scalar `λ`. Arkworks gives

   ```text
   β = 21888242871839275220042445260109153167277707414472061641714758635765020556616
   λ = 21888242871839275217838484774961031246154997185409878258781734729429964517155  (G1)
   ```

   Its implementation uses GLV for known-scalar multiplication. Twist
   Frobenius gives analogous useful operations in `G2`. These accelerate
   pairing/scalar operations or constant-size orbit searches; applying them
   to `P` gives `[λa]G`, not `[a²]G`. Negation and order-three symmetry can
   reduce a suitable rho search space by a constant; they do not change its
   square-root exponent.

4. **Preserve subgroup membership.** `G1=E(Fp)` has cofactor one, so the
   current prime-order ambient-group argument applies directly. The entire
   twist over `Fp²` is not `G2`. On `G2`, point generation/relations need a
   subgroup constraint or cofactor projection, and a projection can introduce
   multiple encodings that must be counted. On `GT`, Frobenius/torus
   compression does not remove its order-`r` DLP.

5. **Do not import auxiliary powers.** The large `2^28` factor of `r-1`
   only helps a Cheon-type attack when the required same-secret power points
   are supplied, as in some structured reference strings. A single `P` does
   not give `[a^d]G`. A public pairing generator does not supply these powers.

6. **Cyclotomic squaring is another operation.** Efficient squaring of
   `GT` field elements is useful inside pairing and exponentiation, but
   corresponds to multiplying the hidden exponent by two. It is not the
   squared-point objective.

## 6. Transfer to our sparse-factor-base and coefficient work

For the [current singleton construction](sparse-factor-base-balance.md), use
`q=r`, coordinate bitlength `b=254`, and point-word length `ℓ=509` in `G1`.
Its prime-order whole-ambient-group hypothesis is satisfied here. The
existing balance `O(mrT/L^(m-1)+m³L²)` remains the same. BN254's `j=0`
form simplifies local arithmetic and offers constant symmetries; it does
not itself establish a smaller weighted-contraction cost `T`.

The pairing route changes the representation in a more substantial way:
field multiplication permits number-field norm factorization and smoothness
methods. Applying our generic hash bases to twelve-coordinate `GT` words
would not capture that benefit. It would merely use a more expensive encoding
of a prime-order group.

Our cohomological coefficient test certifies injectivity of specified
coefficient maps. To save work in the NFS setting, it would need to certify
something tied to an explicit tower and its logarithm equations, for example
which unit/Schirokauer columns can be removed or an efficiently evaluable
compressed matrix. It does not by itself generate authentic coefficients,
smooth relations, or a target descent. The missing interfaces recorded in
[the algebraic review](algebraic-complexity-literature-review.md) persist.

There is a useful exact rank caution. If several relation rows arise from
multiplying a number-field element by units, their ideal valuations can
coincide while only unit-map columns change. If those changes span dimension
`d`, `s` distinct ideal-orbit representatives yield row rank at most `s+d`.
Proof: subtract one representative row per orbit and span the residuals.
Counting raw relations is therefore insufficient. Our singular-moment
extraction is rank-free under its own random-label hypotheses; that does not
automatically remove rank assumptions in ordinary target-independent NFS
precomputation.

Likewise, forcing every NFS row to be a descent of a fresh `g^u t^v` would
produce the familiar affine equation `Cz=u+av`. It could let our recovery
lemma apply if generation preserves label uniformity, but would require
roughly factor-base-size many descents. Charging that work is essential;
this observation currently gives no NFS speedup.

A relevant restricted-complexity source is
[Zhu–Lv–Liu, DCC (16 Feb 2026)](https://link.springer.com/article/10.1007/s10623-025-01788-5).
Its claimed `L[1/3,(32/9)^(1/3)]` floor is within a current NFS construction
and cost framework, not all DLP algorithms. The visible Appendix A reasons
with norm-size estimates; it must not be used as a pointwise lower bound on
every algebraic norm, or as a lower bound against our coefficient/tensor
approach. A full theorem-hypothesis audit remains to be done.

## 7. Checked reduction and strongest missing lemma

[SqDHPairingTransfer.lean](../lean/SqDHPairingTransfer.lean) now proves the
**exact reduction through an injective linear map**, viewing `GT` additively.
If `φ:G→ₗ[Fr]H` is injective and `d • φ(G)=φ(P)`, injectivity gives
`d • G=P`. With `P=a • G`, applying `d` to `P` yields `a² • G`.
The checked optional-scalar wrapper returns an empty list or that correct
singleton. All eight theorem audits pass warning-free, with standard Lean
axioms only; see the [validation record](../validation/pairing-transfer-results.json).
The theorem assumes an injective linear map: it does not construct the
actual BN254 pairing, produce a logarithm, or formalize NFS costs. An
algorithm's probability and cost bounds must still be transported through
this wrapper with pairing, checking and scalar multiplication charged.

For curve-specific algebra, useful next certificates are: the actual tower's
irreducibility and residue-map commutation; Frobenius-orbit logarithm
compression; subgroup preservation; and kernel preservation under allowed
unit-column elimination. None needs an ECC attack run.

The strongest unresolved analytic input is a **costed target-descent and
distinct-relation theorem for an explicit Ethereum tower**, with enough
smoothness probability and controlled dependencies/rank to justify its
claimed total or amortized cost. The simple pairing reduction is already
available. Proving that analytic input, or replacing it with a genuinely
cheaper certified relation extractor, is the meaningful research gap.

For finite-size comparisons retain three ledgers: our explicit Boolean
contraction plus recovery cost, conventional exact-parameter STNFS estimates,
and newer conditional instruction models. At present none of our coefficient
lemmas proves an improvement over the best BN254 finite-field route.
