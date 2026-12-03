# Direct squared-point reconstruction

The target throughout is: from the public generator G and P=[a]G, output
[a²]G. Recovering a as a scalar is not required. For one fresh input we count
setup, feature generation, reconstruction, lifting, and list cleanup.

This note develops a direct feature-based route; its small-rank premise remains open.
Separately, our fixed-arity index-calculus audit gives an asymptotic sub-square-root
route using a certified decomposition algorithm. See
[sqrt-barrier-audit.md](sqrt-barrier-audit.md) for its scope and concrete limitations.

## A public-feature identity

Let F_p be the coordinate field and let q be the odd prime subgroup order.
Keep these two fields separate. On nonzero scalars define
\[
 f(k)=x([k]G)^B,\qquad M_{u,v}=f(uv).
\]
Since f is even, indices can be scalar classes modulo sign. Choose public
landmarks t_1,...,t_s and write
\[
 A_{ij}=f(t_i t_j),\qquad v_i(P)=x([t_i]P)^B.
\]
Every entry of v is directly computable from P with known scalar multiplications.

If the row M[a,*] lies in the span of the landmark rows and Ad=v, then
\[
             x([a^2]G)^B=v^T d.
\]
Symmetry makes this true for every solution d, including when A is singular.
If A is invertible, take d=A^{-1}v. These are the checked theorems
square_feature_from_solution and square_feature_from_inverse in
[SqDHLandmarkFeatures.lean](../lean/SqDHLandmarkFeatures.lean).

A global rank bound s and an invertible spanning principal block suffice.
The row-span assumption is explicit: the Lean identity does not establish a
small rank, discover landmarks, or supply an unknown coefficient.

## Exploiting the Hankel structure

Put h=(q-1)/2 and assume p does not divide h. Fix a generator gamma of the
scalar-class group. If f has exactly s nonzero multiplicative Fourier
coefficients over a splitting field, choose t_i=gamma^i for 0≤i<s.
Then A is Hankel: its entries require only 2s-1 public samples.

Over the splitting field,
\[
 A=V\,\mathrm{diag}(c_\chi)\,V^T,\qquad
 V_{i,\chi}=\chi(\gamma)^i.
\]
The characters are distinct and every c_chi is nonzero, so the Vandermonde
matrix V and A are invertible. This proves the spanning reconstruction under
the exact support hypothesis. The final system and its solution are over F_p;
constructing the splitting field is unnecessary.

Nonsingular Hankel systems can be solved in O(M(s) log s) field operations,
where M(s) is polynomial multiplication cost. This includes arbitrary finite
fields. A dense inverse is unnecessary. See [Superfast Hankel-system bound, Remark 4.3](https://kaltofen.math.ncsu.edu/bibliography/25/KY25.pdf),
which gives the precise statement and references the original
Brent–Gustavson–Yun algorithm.

Consequently, conditional on a correct s and the support hypothesis, the
predictor uses O(s log q) group operations and nearly linear field work, plus
the cost of obtaining the public generator gamma if needed. Charge recurrence
discovery/certification as well: a recurrence fitting a short prefix does not
certify the full period. Neither the support hypothesis nor a cheap
certification method is currently established for secp256k1.

## From a tag to a point list

Given c=x([a²]G)^B, find field roots of Z^B-c, lift them to curve points,
and retain valid subgroup points. Include O to handle P=O, or handle that
input separately. There are at most 2B+1 candidates.

[SqDHPowerTagLists.lean](../lean/SqDHPowerTagLists.lean) checks inclusion and
the cardinality bound for an abstract abscissa map with nonidentity fibers
of size at most two. Its Finset definition enumerates the finite point domain;
it is a mathematical specification, not an efficient implementation.

Numerical B is not necessarily the right list-size parameter. For nonzero c,
the number of field roots, if any, is gcd(B,p-1). In particular, if B is coprime
to p-1, compute d=B^{-1} mod (p-1) and recover the single abscissa c^d.
Only the two ordinate choices remain. Large exponents can thus have small
output lists; this does not establish a cheaper predictor.

For general B, keep the full rootfinding/lifting cost R(B,p) explicit rather
than assuming it equals the number of roots. Independently blinded calls and
the repeated-list selection in the README can isolate the squared point
without assuming a membership oracle.

## Approximate spectral support

A probabilistic relaxation is possible. Suppose f differs from an s-term
Fourier function f_0 on a fraction delta of scalar classes. Choose uniform
tau and use training entries f(tau² gamma^(i+j)) and query features
f(a tau gamma^i), all directly computable from public points.

Let kappa=gcd(2,h)≤2. Over independent uniform nonzero scalar class a and tau,
the probability that any training position, query position, or output a²
lies in the disagreement set is at most
\[
 kappa(2s-1)delta+s\,delta+kappa\,delta=(2kappa+1)s\,delta.
\]
When all positions agree, the Hankel formula is correct. Its exact block is
V diag(c_chi chi(tau²)) V^T, so tau never destroys invertibility.

This is an average-input statement. Random tau alone does not randomize a².
For an arbitrary fixed input, first use an independent affine blinding
P'=uP+vG, handle P'=O exactly, then unblind the point candidates. The existing
blinding identities apply. A theorem giving delta much smaller than 1/s
would yield a useful predictor, but no such approximation has been proved.

## Geometric rank restriction — not Lean-formalized

For ordinary j=0 curves, assume the geometric endomorphism ring is
Z[zeta], zeta²+zeta+1=0, and the used endomorphisms preserve the subgroup.
This is the setting motivating the secp256k1 investigation.

Choose r=Omega(D) nonassociated primitive Eisenstein integers alpha_i of
norms in [D,2D], with 2D<min(p,q). Their kernels are cyclic: a noncyclic
separable kernel contains E[ell], forcing factorization through [ell] and
contradicting primitive coefficients. A generator of ker(alpha_i) belongs
to no other selected kernel; otherwise isogeny factorization and the norm
ratio below 3 force the two endomorphisms to be associated.

Each rational function x(alpha_i(P))^B therefore has a private pole. A
nonzero linear combination has polar degree at most
\[
                 2B\sum_i N(alpha_i)\le4BDr.
\]
It cannot vanish at all q-1 nonidentity subgroup points when q-1>4BDr.
The resulting evaluation columns are independent, yielding
\[
                  \operatorname{rank}M=\Omega(\sqrt{q/B})
\]
in the growing range. Taking 8D<q also makes the corresponding scalar
columns distinct modulo sign. This is a geometric derivation still awaiting
formalization; the [kernel-factorization theorem](https://taucetiproject.org/docs/TauCeti/AlgebraicGeometry/EllipticCurve/Isogeny/Factorisation.html)
is an existing ingredient.

A similar argument for an s-term approximation gives
delta ≥ 1/(s+1)-O(B(s+1)/q). Thus very accurate approximation cannot have
s much smaller than sqrt(q/B).

This restriction depends on the rational degree B, not merely the finite-field
power fiber size. It does not exclude short circuits for high-degree tags.
Dense s² arithmetic would be expensive, but the structured Hankel method
avoids that particular cost. When B is also the charged root-enumeration
budget, the necessary scale s+B is minimized around q^(1/3).
This is an unexcluded parameter window, not a rank upper bound or an algorithm.

The next substantive requirement is a useful exact or approximate rank upper
bound for a computable tag, together with a cheap way to obtain the recurrence.
The cohomological coefficient test has not yet supplied that requirement.
