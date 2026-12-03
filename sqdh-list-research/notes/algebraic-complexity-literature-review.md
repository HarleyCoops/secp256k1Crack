# Algebraic structure and complexity routes to squared-point recovery

Reviewed 2026-12-03. Input: G and P=[a]G in an odd prime-order subgroup of
order q on E/F_p. Output: [a²]G. This is a theory review with primary-source
checks and connections to the local coefficient-test work; no ECC experiments
were run and no new upstream Lean project was rebuilt for this review.

The strongest actionable route remains efficient relation generation followed
by the local sparse recovery. The literature also gives sharper ways to reject
unproductive direct-formula and short-recurrence proposals. The cohomological
test supplies a uniqueness/injectivity interface; it does not yet supply the
public-input evaluator needed to turn that interface into an algorithm.

## 1. A fixed geometric map cannot be scalar squaring

Every rational map E→E extends to a morphism and has the form Φ(Q)+T, where
Φ is a group homomorphism. This holds in positive characteristic and at any
map degree. [Galbraith, Theorem 9.2.1 and Corollary 9.2.3](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf#page=3).

Our deduction: such a map agrees with [a]G↦[a²]G at at most two distinct
residues a. Agreements at a,b imply

    [a−b]Φ(G)=[a²−b²]G,
    Φ(G)=[a+b]G,       T=[−ab]G.

The inverse of a−b modulo q is valid because Φ(G) is q-torsion. Agreement
at a third residue c would force (c−a)(c−b)=0 in F_q. In particular,
agreement at O,G,2G already fails. A fixed catalogue of J such maps covers
at most 2J subgroup inputs, even if its branch is selected after seeing P.

This concerns maps that send the entire geometric curve into E. Finite-field-only
interpolation, Boolean decisions, unrestricted target-dependent catalogues,
and multivalued correspondences are outside the assertion. The earlier
[correspondence note](open-directions.md) has α=1 for a graph; the degree of
the map itself need not be one.

## 2. What additional curve structure actually supplies

### Endomorphisms and isogenies

A supplied endomorphism that preserves the prime subgroup acts there by a
fixed scalar. It can accelerate known scalar multiplication and orbit
collisions. Squaring through it would require preparing one whose action
on G is exactly the unknown P; evaluating a given map does not provide
that preparation procedure.
The local [order-three orbit construction](orbit-block-squaring.md) already
uses the j=0 symmetry while retaining square-root-scale work.

Jao–Miller–Venkatesan establish, under GRH, random reducibility between curves
in a fixed endomorphism-ring level of an isogeny class. The reduction needs a
solver on a positive proportion of those curves; it does not create that
solver. Isogenous curves over the same base field have the same point count.
Thus moving within that class does not turn a nonanomalous curve into a
trace-one curve or change the embedding degree ord_q(p) for its fixed subgroup.
[Jao–Miller–Venkatesan, Theorem 1.1 and Corollary 1.2](https://web.williams.edu/Mathematics/sjmiller/public_html/crypto/handouts/JaoMillerVenkatesan_DoAllEllCurvesSameDiscreteLog.pdf#page=3).

The existing [isogeny differential readout](../../semaev-last-fall-lean/research/semaev-isogeny-norm-differential-readout.md)
is useful for auditing a proposed reduction: sufficiently small supplied
paths can expose their scalar action through degree and differential data.
Preparing a path that sends G to the unknown P remains a separate task.

### Pairings

Even where one can compute a nondegenerate quadratic tag
e(P,ψ(P))=e(G,ψ(G))^(a²), the tag lives in a multiplicative target group.
Returning [a²]G needs an inverse transport, not just another pairing
evaluation. The Weil pairing on P with itself is alternating and gives one;
a suitable second argument or distortion map is essential. Ordinary
endomorphisms preserving the same cyclic subgroup do not supply one.
The pairing-inversion literature explicitly separates fixed-argument
inversion from easy forward pairing computation.
[Galbraith–Hess–Vercauteren, Aspects of Pairing Inversion](https://homes.esat.kuleuven.be/~fvercaut/papers/pairing_inversion.pdf).

### p-adic and cohomological linearization

Smart's trace-one attack uses #E(F_p)=p and a suitable lift modulo p² to
recover the scalar through a p-adic logarithmic ratio. It is a real example
of geometric structure producing a fast evaluator, with its exceptional
parameter condition essential. It does not extend to an arbitrary q≠p
subgroup merely by invoking a formal logarithm or crystalline cohomology.
[Smart, The Discrete Logarithm Problem on Elliptic Curves of Trace One](https://link.springer.com/content/pdf/10.1007/s001459900052.pdf).

## 3. Summation polynomials: the solver must be part of the theorem

Semaev's original prime-field proposal reduces relation generation to bounded
solutions of explicit modular polynomial equations. It supplies the reduction
and summation polynomials; the required sufficiently fast constrained solver
is a separate input. This is exactly the interface the modern contraction
construction fills asymptotically.
[Semaev, 2004](https://eprint.iacr.org/2004/031.pdf).

Weil descent has genuine algorithmic uses for extension fields. Gaudry's
small-dimensional abelian-variety method applies to Weil restrictions over
small-degree extensions, with heuristic complexity estimates. A prime field
has no proper finite subfield; the same parameter saving cannot be obtained
by simply renaming its coordinates as a descent system.
[Gaudry, Index calculus for abelian varieties of small dimension](https://www.sciencedirect.com/science/article/pii/S074771710800182X).

The first fall degree must not be used as a substitute for solving degree.
Kosters–Yeo exhibit very low first-fall behavior in characteristic two without
justifying a comparably low regularity degree. Their variable-arity hardness
statement also has an explicit assumption; it is not an unconditional lower
bound for every fixed-arity relation problem.
[Kosters–Yeo, Notes on summation polynomials](https://arxiv.org/abs/1503.08001).

Huang–Kosters–Yang–Yeo bound last fall degree for zero-dimensional Weil-descent
systems using original-system degree, last fall degree and solution count.
Their warning is directly relevant: summation-polynomial systems before field
equations need not be zero-dimensional. A small number of final finite-field
solutions is not alone the hypothesis of their theorem.
[On the last fall degree of zero-dimensional Weil descent systems](https://arxiv.org/abs/1505.02532).

Petit–Kosters–Messeng investigate prime-field approaches and identify a
generalized root-finding problem as a central missing primitive. This is a
better target for a cohomological transfer than assuming generic Gröbner
methods will inherit a degree bound from an injective coefficient window.
Their experiments and heuristic discussion do not certify a uniform fast
solver. [Algebraic approaches over prime fields, especially Section 5](https://people.maths.ox.ac.uk/petit/files/16PKC_primeECDLP.pdf).

## 4. A published obstruction to extremely short landmark recurrences

Mérai–Winterhof, Theorem 2, study r_n=f([e^n]G). For nonconstant affine regular
f with pole degree deg(f)<q^δ, δ<1, and t=ord_q(e), they prove

    linear complexity(r_n) ≫ t / (q^(2/3) deg(f)^(1/3)).

For primitive e and f=x^B, deg(f)=2B, so the bound is Ω((q/B)^(1/3)), with
the stated degree-range condition and a constant depending on δ.
[Mérai–Winterhof, Theorem 2](https://arxiv.org/pdf/1509.06909#page=6).

Transfer to our [landmark kernel](direct-square-reconstruction.md): when the
coordinate-field characteristic does not divide the period, a periodic
sequence's minimal recurrence degree equals the size of its nonzero Fourier
support over a splitting field. The theorem therefore excludes polynomially
short exact support for bounded-degree tags. It is weaker than our unformalized
j=0 private-pole square-root bound, but applies more broadly. It leaves
sub-square-root recurrence lengths, high-degree tags and approximate kernels
open; it is not an arbitrary algorithmic time lower bound.

## 5. What the cohomological coefficient test contributes

The local [unequal-axis theorem](../../semaev-last-fall-lean/research/semaev-unequal-axis-coefficient-test.md)
proves injectivity under the reciprocal budget Σ_i 1/A_i < Σ_j 1/B_j.
Its geometry uses cohomology concentration on the elliptic signed-sum
components. For a fixed small multiplier space, this yields a polynomial
matrix with an exceptional-target count controlled by a nonzero minor.
The [split-elimination work](../lean/SemaevCoefficientSplitElimination.lean)
preserves solutions and kernel/cokernel information through a known split.

There are three distinct algorithmic inputs still to supply:

1. A proof that the unknown relevant object lies in the declared small
   multiplier space, with the same frozen grids/parameters used by the test.
2. A method to obtain its authentic retained coefficients from P, rather
   than from a supplied candidate or a supplied hidden multiplier.
3. A costed evaluator for the matrix or its compressed products; existence
   of a small inverse description is insufficient.

The [syndrome analysis](../../semaev-last-fall-lean/research/semaev-coefficient-syndrome-terminals.md)
already shows why a one-field-element separating hash need not be one cheap
literal query. The [compact indicator analysis](../../semaev-last-fall-lean/research/semaev-compact-indicator-extraction.md)
also gives target-dependent low-generator-count presentations whose selector
construction can hide the entire search. These are useful model-specific
obstructions, not universal lower bounds.

For an explicit V-variable Macaulay system truncated at total degree D, even
the monomial width is binomial(V+D,D). An upper bound on D is meaningful only
together with the actual V, field equations, coefficient-generation cost and
the matrix algorithm. The current cohomology theorem proves neither that
width is small nor that a degree-bounded solver reaches the desired witness.

## 6. Complexity models that must remain separate

| Model or invariant | What it can certify | What it does not certify here |
|---|---|---|
| Global algebraic map E→E | Translation-plus-homomorphism rigidity | Finite-field coordinate algorithm complexity |
| Polynomial degree / polar degree | Zero counts, geometric rank and branch coverage | Circuit size: repeated squaring builds enormous degree cheaply |
| Fixed finite-grid coefficient map | Injectivity of a specified representation | Cheap acquisition of its authentic rows |
| Generic-group algorithm | Square-root-type query limitations | Algorithms exploiting the actual coordinate encoding |
| Formal arithmetic/tensor circuit | Polynomial-identity or tensor computation cost in its stated model | Boolean addressing, finite-field reductions or a particular numerical instance |

Shoup's generic-group bounds concern algorithms that do not exploit special
encoding properties. They cannot rule out the non-generic contraction routes
already reviewed. Conversely, faster scalar arithmetic does not itself
provide the missing relation or its coefficient syndrome.
[Shoup, Lower Bounds for Discrete Logarithms and Related Problems](https://www.shoup.net/papers/dlbounds1.pdf).

The OpenAI tensor release distinguishes formal polynomial identities from
finite-field function evaluation, and finite-dimensional formalized scope
from stronger paper statements. The ETH release uses an ordinary finite
machine but retains its explicit network, precision and local-evaluation
requirements. Neither transfers a lower bound or an evaluator merely because
our equations can be called a tensor contraction.
[Official tensor scope](https://github.com/openai/math/blob/main/lean/docs/379.md),
[official ETH scope](https://github.com/openai/math/blob/main/lean/docs/378.md).

## 7. Priority transfers and the precise missing result

| Priority | Candidate | Quantitative target and remaining proof |
|---|---|---|
| 1 | Parsimonious slot-base network plus bounded-two weighted extraction | The unique-extension composition and Boolean count identity now pass in the [local source slice](../upstream/README.md); finish the weighted count-to-coefficient interface. Then per trial the charged cost is setup + O(N T_weight + mN² field work), with N rows and all target/bit costs retained. This is the closest complete route; the contraction engine's finite-size cost remains decisive. |
| 2 | Coefficient-test compression feeding sparse moments | Supply a public-input construction of a dimension-r operator and authentic right-hand side, plus matrix-vector cost A(r). Recovery costs roughly rA(r)+r² field operations before bit factors. To beat sqrt(q), setup and this entire recovery/coverage ratio must do so. Injectivity alone supplies neither construction nor A(r). |
| 3 | A high-degree but cheaply evaluable coordinate tag with short or approximate spectral support | Prove an upper bound on actual support r, or an approximation with useful success ε, and certify it cheaply. Require total generation/decoding work divided by ε to be o(sqrt(q)). The new published recurrence lower bound rejects very low-degree/polylog-support hopes but does not close the high-degree or approximate regime. |
| 4 | A dedicated constrained-root solver using the geometric decomposition | Prove a solving/last-fall or structured elimination bound for the actual field/grid equations and charge the resulting width. Fixed-arity NP or generic complexity rhetoric is insufficient. A successful evaluator here would improve the engine rather than only its extraction wrapper. |

The first transfer now has checked local counting, decoding and parsimonious
network components in [bounded-fiber extraction](bounded-fiber-extraction.md). The other three
are explicitly unresolved mathematical/algorithmic interfaces. The review
does not identify a faster concrete 256-bit point-squaring procedure or prove
optimality of the current construction.
