# Replacing the decomposition engine with ordinary tables

This gives an implementable replacement for the enormous compiled lookup
tree, but it does not preserve the sub-square-root exponent. Let q be the
prime group order, f the factor-base size, and m a fixed relation arity.
All construction, relation collection and recovery costs are charged.

## A necessary cost in the fixed-dictionary model

Store at most M distinct group points, each with a verified factor-sum row.
A uniform group target hits this dictionary with probability at most M/q.
The random-column rank wrapper needs at least f accepted rows before its
matrix can have full column rank. For N target probes, linearity of
expectation gives E[hits]≤NM/q, without requiring independent hit events.
If full rank has probability at least δ, then

    δ f q ≤ N M,
    M + N ≥ 2 sqrt(δ f q).

Here a probe includes one tested target/complement against the fixed
dictionary. Enumerating many right-hand sums entails many probes. The
bound assumes the method obtains its rows this way; it does not apply to
arbitrary coordinate calculations, information extracted from misses, or
an algorithm that obtains the target without collecting full rank.

[SqDHDictionaryFrontier.lean](../lean/SqDHDictionaryFrontier.lean) checks
the finite success-count inequality, its incidence-to-probability step,
and the square-root cost inequality. Uniform sampling is represented by
an explicit incidence upper-bound hypothesis; a concrete sampler's
identification with that interface remains a written step.

If all stored points instead have already known logarithms, one hit can
finish the target, so the analogous full-setup frontier is M+q/M, of
square-root scale. This does not assume those logarithms can be obtained
for free on a prescribed coordinate factor base.

## Achieving the table frontier with sampled partial sums

Assume the already audited fixed-model coverage property: a constant
fraction ρ of group targets have an m-term representation, and f^m is
within fixed-m constants of q. Split the m positions into h and m−h,
where h≥(m+1)/2. Sample M≤f^h left tuples independently with replacement,
store their sums and one canonical row per distinct sum, and enumerate
all f^(m−h) right tuples per target.

For each covered target fix one witness, solely for the analysis. Its
left tuple appears with probability

    1−(1−1/f^h)^M ≥ M/(2f^h).

Thus the mean hit density over tables is at least ρM/(2f^h).
For every table the density is at most M f^(m−h)/q=O_m(M/f^h).
Together these bounds imply a positive fixed-m fraction of tables have
hit density Ω_m(M/f^h). No independence of distinct sum values is assumed;
duplicate sums do not invalidate the witness argument.

On a good table, oblivious relation collection uses
O_m(f f^h log f/M) target calls. A call scans f^(m−h) right sums, giving
total relation work Õ_m(fq/M). Independent challenge blindings cost
Õ_m(q/M), which is smaller. A fresh table and a capped collection attempt
can be repeated, accepting only a verified scalar certificate.

The resulting full constant-success work is

    Õ_m(M + fq/M + f²).

At M≈sqrt(fq), this is q^(1/2+1/(2m)+o(1)) for m≥3 and
f=q^(1/m), including even m. For example:

| m | Table replacement exponent | Fast-engine wrapper exponent |
|---|---:|---:|
| 4 | 5/8 | 1/2 |
| 5 | 3/5 | 2/5 |
| 7 | 4/7 | 2/7 |

The fast-engine column is asymptotic and retains its program/table setup
cost; it is not a finite-size estimate. The sampled-table argument and
its implementation costs are written mathematics, not locally formalized.

## Why quadratic equations and birthday filtering do not settle it

Fixing m−1 summands and testing whether the complement is in the factor
base succeeds with probability f/q for a uniform target. Collecting f
rows this way costs order q probes, before logarithmic factors. Solving
the last two-point Semaev equation after fixing one abscissa implements
the same complement search; its small polynomial degree alone does not
raise the hit density.

Wagner's generalized birthday algorithm suggests a more interesting
replacement, but its joins are additional algorithmic work. At the sparse
existence threshold, filtering can discard the few available solutions.
For example, four lists of size q^(1/4) have order-one expected solutions;
a b-bit pair-sum filter retains only a 2^(−b) fraction, so repeated trials
cancel the apparent saving in that model.
[Wagner, Sections 2–4](https://www.enseignement.polytechnique.fr/profs/informatique/Francois.Morain/Master1/Crypto/projects/Wagner02.pdf).

A conditional target is m=16 and f=q^(1/5): if nested restricted
elliptic-curve pair-sum joins could be computed in near input-plus-output
time, with the necessary distribution and constant-coverage guarantees,
Wagner-style relation search would cost Õ(f) per relation. The sparse
wrapper would then cost Õ(f²)=q^(2/5+o(1)). The missing operation is

    J_S(A,B) = {(U,V) in A×B : U+V lies in S}

without checking all pairs. A coordinate hash does not supply that join.
There is no impossibility claim here: the OpenAI counting/contraction
results and newer DLP algorithms are being examined precisely as possible
ways to supply or bypass this missing operation.
