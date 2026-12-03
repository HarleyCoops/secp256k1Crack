# Concrete cost of the certified decomposition engine

The fixed-arity theorem supports our asymptotic construction, but its final
machine does not supply a usable full-setup 256-bit decomposition routine.
Source inspection identifies a specific reason: queries at that size take
a branch containing precomputed answers in a literal decision tree. Its
construction and description are fixed constants in the asymptotic theorem.

All source references below are pinned to commit
d1deb5abe008e981206ed58cbd83012b6afc3740 of kaarelkaarelson/fast-ecdlp.
This is the decomposition source used by our other research, not a new
assumed square-DH oracle.

## The actual short-input branch

Write m=r+1 for the decomposition arity. The final theorem selects
engFullH, whose guard uses

    T₁(m) = max(18m²+3m+1, 4(1544832m)⁴).

The reduced length n of a valid query satisfies

    n ≤ 6 bits(p) + 3m + 1.

For every m≥2 and bits(p)≤256, this upper bound is below T₁(m).
The exact two examples are:

| m | Reduced-length upper bound | T₁(m) |
|---|---:|---:|
| 5 | 1552 | 14238526124970147777085440000 |
| 7 | 1558 | 54698721961685319700451426304 |

The definitions and branch connection are in
[L92_Hr3](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/ECDLP/L92_Hr3.lean#L68),
[L65_Fam](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/ECDLP/L65_Fam.lean#L19),
[L92_Count](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/ECDLP/L92_Count.lean#L173),
[L92_Br](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/ECDLP/L92_Br.lean#L13),
and the final selection in
[L104_Final](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/ECDLP/L104_Final.lean#L65).

The lookup command dispatches over every length ℓ<T₁. For each such length,
it constructs a complete binary tree probing 7ℓ cells. Both children are
explicitly constructed at every branch. The answer at a leaf is defined
from whether the exact decomposition count is positive.
[L92_LookOk](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/ECDLP/L92_LookOk.lean#L52),
[L92_Look](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/ECDLP/L92_Look.lean#L35),
[L92_Tree](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/ECDLP/L92_Tree.lean#L12).

Thus the literal command contains a tree with 2^[7(T₁−1)] leaves. For m=5
the exponent is 99669682874791034439598079993. Constructing that literal
description costs at least its output size; supplying its precomputed
answers also needs a computation. The source gives no inexpensive table
constructor. Its noncomputable Lean definition specifies finite answers;
those answers could in principle be obtained by exhaustive enumeration.

[SqDHCompiledThreshold.lean](../lean/SqDHCompiledThreshold.lean) checks the
transcribed threshold arithmetic, the all-m 256-bit inequality and the
abstract full binary-tree leaf count. The identification with upstream
command syntax is source inspection, not an imported Lean theorem.

## Correct interpretation

This does not invalidate the fixed-m asymptotic theorem. Each m has one
finite machine; however enormous its description, it is a constant as p
grows. The same constant cannot be omitted when assessing whether we can
construct and use that machine on a fresh 256-bit input.

The precise full-setup accounting should therefore retain an additive
program/table construction cost S_m alongside our f² and f·D_m terms.
Adding this finite fixed-m constant preserves the asymptotic exponent;
it supplies no small finite-size bound for S_m.

The tree-size bound concerns this literal implementation. It does not
exclude compressed tables, another program computing the same function,
or a specialized engine that bypasses the branch. T₁ is a sufficient
threshold chosen by the proof, not a lower bound for all implementations.
Any such replacement would need its own cost analysis.

The short-input branch also explains why the machine's small query-step
bound cannot be quoted as its total setup cost. This is finite preprocessing
inside a program, not access to an external square-DH oracle.

## The v2 exponent label does not give a p^(1/4) decomposer

The v2 base-case exponent near 1/4 is per clique-network bit. It multiplies
network size U≤c₁mL, where L is the field bit length. It is not a quarter
of L. Its recursive schedules reduce that leading coefficient only at
enormous sizes. The paper also distinguishes word-query cost from machine
cost and leaves some overhead constants untracked.
[v2 paper, pp. 11–12 and 38–40](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/paper.pdf#page=11).

The advertised schedule thresholds are therefore not complete finite-size
runtime certificates. The eventual quantitative growing-arity bounds use
additional engine/network hypotheses and should remain separate from the
unconditional fixed-m search theorem.
[Formalization scope](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/README.md).

## A concrete target for a replacement

For the sparse wrapper, f≈q^(1/m) and roughly f log f/ρ decomposition calls
are needed on a model with coverage ρ. Besides the f² linear algebra, an
actual decomposition bound D_m(p) must be charged, along with model
selection, construction and verification.

Ignoring coverage and logarithmic costs already gives the optimistic
necessary target

    D_m(2^256) much smaller than 2^(128−256/m).

This is approximately 2^76.8 at m=5 and 2^91.43 at m=7. Those are ceilings
for a potentially useful per-call bound, not achieved costs or sufficient
conditions. The literal certified machine does not meet the full-setup
criterion. Its asymptotic existence alone cannot choose the fastest method
at this particular curve size.

The next substantive improvement must supply a cheaper ordinary-input
decomposer, a quantified replacement for the network engine, or a direct
square-tag computation. Further savings in linear algebra help only after
that cost is addressed.
