# Can the square-root barrier be broken?

**Update:** [sparse single-target recovery](sparse-single-target-recovery.md)
improves the dense wrapper below from q^(3/m+o(1)) to q^(2/m+o(1)).
This note preserves the underlying search-theorem audit and original
coverage argument used by both wrappers.

The newer [concrete-engine audit](concrete-engine-cost-audit.md) identifies
the final machine's huge precomputed lookup branch at 256-bit sizes. Its
construction cost is a fixed constant in the asymptotic result, not a
justified negligible cost for a fresh concrete input.

The input is a known generator G and a point P=[a]G in an odd prime-order
elliptic-curve group of order q. The output is the point [a²]G. We count all
setup for one fresh input. Scalar recovery is permitted as an intermediate
step but is not the required output.

## Main finding from our earlier research

Our [prime-order counterexample audit](../../semaev-last-fall-lean/research/semaev-prime-order-counterexample-audit.md)
derives, for every fixed m≥7 and sufficiently large prime coordinate field,
a classical coordinate-access algorithm with constant success and total work

\[
                 q^{3/m+o(1)}.
\]

For m=7 this is q^(3/7+o(1)), below the square-root exponent. It first recovers
a, then returns [a]P, adding O(log q) group operations. Thus it gives one
candidate squared point with constant success. No supplied square-DH oracle
or precomputed factor logs are inputs.

This corrects the earlier broad statement in this directory that no
index-calculus exponent improvement was established. The direct Hankel
route remains conditional, and no faster concrete algorithm for a 256-bit
curve has been established by this investigation.

## What supplies the decomposition algorithm

The specialized ingredient is Kaarelson's fixed-arity search theorem
ECDLP.subexponentialRate. For each fixed m it provides one finite-alphabet
Turing machine computing the lexicographically least valid m-term
short-interval decomposition, or reporting that none exists. For every
k≥1 its time on L-bit input is at most C_(m,k) 2^floor(L/k).
Canonical curve and target coordinates have L=O(log p), so the bound is
p^o(1) for fixed m.

The machine includes the search engine. Calling it an assumed SqDH oracle
would misstate the theorem. It solves a particular structured
decomposition problem using the curve's coordinates; it does not operate
in the generic-group model.

Verification evidence inspected on 2026-12-03:

- [Solution theorem, pinned source](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/Solution.lean).
- [Exact challenge and input encoding](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/Challenge.lean).
- [Comparator configuration](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/lean/comparator.json), naming ECDLP.subexponentialRate, permitting only propext, Classical.choice and Quot.sound, and enabling Nanoda.
- [Successful public CI run](https://github.com/kaarelkaarelson/fast-ecdlp/actions/runs/41396680438), head d1deb5abe008e981206ed58cbd83012b6afc3740. Its fetched log reports acceptance by Lean's default kernel and Nanoda, and PASS comparator.json.

We inspected the source, run metadata and actual job log. We did not rebuild
that upstream toolchain locally. This evidence concerns the original search
theorem. The separate v2 counting project was not run by the inspected CI.

## Where the exponent comes from

1. Choose a random isomorphic model of the curve and the structured interval
   factor base, with f=O(q^(1/m)) columns. Enumerate and verify its points.
2. On a positive fraction of models, the corrected written energy/coverage
   argument gives a constant fraction of decomposable targets. The argument
   covers j=0, including the shape of secp256k1.
3. For an unfinished relation span, select a standard vector e_i outside it.
   Query a fresh uniform target rG+σ A_i, with σ an independent fair bit.
   Conditional on the target, the two corrected rows differ by e_i; at
   least one increases rank. This avoids an unproved random-matrix-rank
   heuristic.
4. Collect O_m(f) verified rows with constant success. Dense incremental
   elimination and solving cost O(f³ polylog q); decomposition calls cost
   f q^o(1). The factor logs are recovered from these rows.
5. Blind and decompose the challenge, recover its scalar, and return [a]P.

All setup and recovery costs are included. The detailed
[written reduction](../../semaev-last-fall-lean/research/semaev-prime-order-counterexample-audit.md)
and [decomposition audit](../../semaev-last-fall-lean/research/semaev-kaarelson-decomposition-audit.md)
record the model and three corrections to the original coverage wording.
Our re-audit found no failure in that corrected composition.
The complete coverage and running-time theorem is a written proof;
the local Lean files cover finite rank-increase and support-counting steps.
The whole q^(3/m+o(1)) result is not newly Lean-formalized in this directory.

## Asymptotic improvement is not a 256-bit cost estimate

The constants and thresholds may depend enormously on m and the requested
subpower exponent. Substituting q≈2^256 into q^(3/7) and discarding those
costs would not give a justified attack estimate.

The upstream [v2 scope and limitations](https://github.com/kaarelkaarelson/fast-ecdlp/blob/d1deb5abe008e981206ed58cbd83012b6afc3740/v2/README.md)
reports a best proven crossover at log2(log2 p)≥6.292·10^7
(or 4.372·10^7 for a separate free schedule). It says those crossover
formalizations check schedule arithmetic, not all engine/base-case
ingredients. These are upstream schedule bounds, not a concrete bound
proved here for our dense-elimination variant. They illustrate why this
asymptotic theorem currently gives no demonstrated speedup at real key sizes.

For each desired positive exponent α, one may choose a fixed m>3/α.
This quantifier statement does not by itself give uniform constants for a
growing-m algorithm or a practical implementation.

## What the cohomological and coefficient work contributes

The coefficient elimination and reconstruction files prove exact identities
once the relevant matrices or readouts are available. They do not alone
provide the structured decomposition engine or inexpensive hidden moments.

The direct alternative is to exploit small exact or approximate translate
rank of an ordinary-input coordinate tag. The [Hankel note](direct-square-reconstruction.md)
gives the executable identity and charges structured rather than dense
linear algebra. A suitable rank upper bound remains missing.

The [other research connections](other-research-connections.md) distinguish
proved identities, conditional algorithms and missing evaluation procedures.
For concrete improvement, the priorities are reducing the decomposition
engine's actual costs, or proving a small computable feature representation.
Reusable walk tables improve online time but do not beat square-root total
work for one fresh input.
