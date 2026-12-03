# Full-cost and reusable-preprocessing cases

Input: G and P=[a]G. Required output: [a²]G. The main research benchmark is
one fresh input with all work charged.

| Model | Setup | Online work | Stored data |
|---|---:|---:|---:|
| Fresh generic classical computation | Included | Square-root scale in q | Depends on the collision algorithm |
| Balanced reusable walk table | About q^(2/3) | About q^(1/3) | About q^(1/3) |
| Table tuned for M inputs | About sqrt(qM) | About sqrt(q/M) per input | About M+sqrt(q/M) |

These are asymptotic scales, suppressing logarithmic factors and success
constants. No practical secp256k1 attack is claimed.

## Concrete point-square output

A preprocessing walk starts at Y=[b]G with known b. Carry a square label
R=[b²]G. For the public step delta=h(Y), update
\[
 Y'=Y+[\delta]G,\qquad R'=R+[2\delta]Y+[\delta²]G.
\]
Store the final Y and R. The online walk starts at P and tracks a known
offset Delta, so its current point is P+[Delta]G. At a stored endpoint,
return
\[
                  R-[2Delta]P-[Delta²]G.
\]
This is exactly [a²]G. No scalar recovery or SqDH oracle is needed.

[SqDHPreprocessedWalks.lean](../lean/SqDHPreprocessedWalks.lean) checks the
label updates, walk invariant, correct output, and singleton-list bound.
It also proves that carrying square labels leaves the underlying walk
unchanged and that a point is output exactly when a table endpoint is found.
Lookup is abstract; efficient implementation requires a dictionary.
The candidate Finset is a specification; a streaming implementation reuses
successive states.

## External coverage theorem and cost deduction

[Rotem–Segev, Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol230-itc2022/LIPIcs.ITC.2022.12/LIPIcs.ITC.2022.12.pdf)
uses s stored chains of length ell. For s ell²≤q/64 it gives success at least
s ell²/(8q)-O(ell^(-c)), advice O((s+ell)log q) bits, and online time
O(ell times scalar-multiplication cost). The success probability averages
over setup and a uniform input. Their explicit walk can carry the square
labels above, preserving its hit event.

The walks use s ell steps. Explicit hash initialization adds nearly linear
work in ell under the paper's unit-cost RAM assumptions:
[Pagh–Pagh, Theorem 1.1 and §3](https://www.rasmuspagh.net/papers/uniform-jour.pdf).
Thus expected setup has scale s ell, suppressing logarithmic factors.

For constant success, s ell² has scale q. The resulting total for M inputs
has scale q/ell+M ell, minimized at ell≈sqrt(q/M), in the applicable parameter
range. This yields about sqrt(qM) total work. The square-labelled adaptation
and this optimization are deductions here; the full coverage/hash analysis
is external and is not formalized in our Lean files.

A fixed sampled setup need not satisfy the averaged success guarantee.
Independent known-scalar probes can estimate its uniform-input coverage;
accepting a good setup requires a confidence analysis. Once a setup with
coverage epsilon is fixed, fresh additive blinding of each challenge makes
the same epsilon apply to each fixed input. Do not silently assume every
table is good or that averaging over shared setup gives independent successes.

With M=1, charging setup retains square-root scale. Reusable preprocessing
changes where the work is paid; it has not improved the fresh-input exponent.
