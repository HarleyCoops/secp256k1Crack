# Further directions — not Lean-formalized

These are research derivations and proposed interfaces, separate from the checked Lean results. They do not establish an efficient list generator or a time lower bound for arbitrary curve-coordinate algorithms.

## A weaker coefficient readout that would generate points

Use a split radix grid with one cell for each scalar in [0,q), and let J_P be its singleton indicator for [k]G=P. Define W_P at that cell by x([k]P), with x(O)=0. The tensor Lagrange coefficient functional tau obeys
\[
 c_B(P)=\tau\left(J_P W_P^B\prod_i g_i'\right)
       =x([a^2]G)^B.
\]
This follows from the singleton support and the weighted grid-evaluation identity. The quotient representation can encode the point weights by per-digit interpolation and elliptic group operations; an efficient contraction of that representation has not been supplied.

If a procedure predicts c_B with probability epsilon, root the explicit polynomial Z^B-c_B over the base field, lift its roots to the curve, filter to the subgroup, and include O. This gives at most 2B+1 candidates and contains the target whenever the prediction is correct. Charge the predictor, preprocessing, degree-B rootfinding, subgroup filtering, and output costs. When B divides p-1, nonzero tags lie in a subgroup of size (p-1)/B; this alone supplies no useful predictive bias.

The target is a contraction algorithm of total cost T with
\[
 (T+L\,\mathrm{polylog}(q))/\varepsilon=o(\sqrt q).
\]
The independently blinded repeated-list wrapper in the README would then have negligible worst-case wrong repeats and sub-square-root total work.

The original coefficient test does not provide this readout. A root-supported indicator satisfies S J_P W_P^B=0 in the grid algebra, so full source-multiplication rows vanish. Restricted injectivity places the indicator outside the permitted multiplier region. Distinguishing a supplied candidate catalogue also does not produce its authentic syndrome. Exact homomorphic grid sketches have the fixed-cell obstruction described in the existing compact-indicator notes.

Workspace context: [radix indicator](../../semaev-last-fall-lean/research/semaev-top-coefficient-ecdlp.md), [coefficient syndromes](../../semaev-last-fall-lean/research/semaev-coefficient-syndrome-terminals.md), [compact indicators](../../semaev-last-fall-lean/research/semaev-compact-indicator-extraction.md).

## Explicit nonlinear interpolation baseline

Choose m nonzero known scalars t_i distinct modulo sign. Compute x_i=x([t_i]G) and z_i=x([t_i^2]G). Interpolate f with degree at most m-1 and f(x_i)=z_i. On P, lift f(x(P)) to at most two curve points, discarding points outside the subgroup.

This is correct on at least the 2m inputs a=±t_i. Uniform additive blinding P'=P+rG and correction Q=Q'-[2r]P-[r^2]G transfers the average guarantee to every fixed input. Handle P'=O separately using its known square O. Preprocessing requires m public training pairs and m coefficients; Horner evaluation costs O(m) field operations, plus lifting and group corrections. Constant success still requires linear-size training under the guaranteed 2m/q coverage. Accidental additional agreements are possible; no improved guarantee has been proved.

## Fixed algebraic correspondences: an unformalized degree bound

Let E be an ordinary elliptic curve over an algebraically closed field, G a point of order n≥3, and C a geometrically integral closed curve in E×E dominating the first projection. Put
\[
 \alpha=\deg(\pi_1|_C),\quad \beta=\deg(\pi_2|_C),\quad D=\alpha+\beta,
\]
and let m count residues a modulo n with ([a]G,[a^2]G) on C.

A derived bound, still requiring a full geometric formalization, is
\[
 m^4\le72\alpha D n^3.
\]
Thus coverage epsilon=m/n implies alpha*D ≥ epsilon^4*n/72.

Here is the proof sketch retained for audit:

1. Set T_h(P,Q)=(P+hG,Q+[2h]P+h^2G). Under the product principal polarization, the Néron–Severi Hermitian matrix of C has diagonal entries beta,alpha. The determinant/intersection formula gives
   C·T_h(C)=C^2+4h^2 alpha^2 ≤ 2alpha beta+4h^2 alpha^2.
   Translation does not change the numerical class.
2. C and T_h(C) are distinct for h≠0 as integers. Otherwise iteration n times preserves a generic first-coordinate fiber by translation by [2nh]P. A permutation power would force a nonzero integer multiple of generic P to be O, impossible because multiplication by a nonzero integer is a nonconstant isogeny. Hence these integral curves have no common component.
3. For the set A of m successful residues, assume m≥3 and set H=ceil(2n/m)≤n-1. Sliding windows of length H+1 and Cauchy–Schwarz give some 1≤h≤H with |A∩(A+h)|≥m^2/(2n). Also H≤3n/m.
4. Every such overlap is a distinct point of C∩T_h(C). Combining the intersection bound and h≤3n/m yields the displayed inequality. The cases m≤2 are immediate.

The geometric dictionary is supported by [Claus Diem's dissertation, §2.2.1, printed pages 45–46, Lemmas 2.10–2.13](https://www.esaga.uni-due.de/f/ulrich.goertz/iem-archiv/dissertation_diem.pdf). The counting bound above is a derivation in this investigation, not a result attributed to that source.

For a union of K integral components all dominating the first projection, the same argument and Hölder give m^4≤72K^2 alpha D n^3 with total projection degrees. A degree-one correspondence is a graph of an elliptic morphism, hence an endomorphism plus translation. On the cyclic subgroup it can agree with scalar squaring at no more than two points: three agreements force its values on G and its translation into that subgroup, reducing to the scalar quadratic equation.

These are restrictions on fixed low-degree algebraic relations. High-degree relations can have short computations: the map P↦[k]P has degree k^2 but takes O(log k) group operations. The degree estimate therefore is not a time lower bound. It also does not cover arbitrary target-dependent relations, branch choices, or succinct circuits.
