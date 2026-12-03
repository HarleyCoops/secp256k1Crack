# Squared-point recovery from a shifted ordinate block

This is an ordinary-input construction for a j=0 curve with an efficient
order-three automorphism. It has an exact success count and square-root
total cost. It is not claimed to be a new generic collision-search method,
the fastest implementation, or an asymptotic improvement over the newer
subexponential algorithms.

Let G generate a subgroup of prime order q, let P=[a]G, and suppose
φ(x,y)=(βx,y) acts as multiplication by a known λ on the subgroup, with
λ²+λ+1=0 and λ≠1 modulo q. The coordinate field and scalar field are
different. The secp256k1 implementation documents these corresponding
primitive cube roots. [libsecp256k1 scalar implementation](https://github.com/bitcoin-core/secp256k1/blob/master/src/scalar_impl.h).

## The finite block

Choose a uniform r modulo q and generate

    W_i = P + [r+i]G,       0≤i<N,

using one starting scalar multiplication, then W_(i+1)=W_i+G.
Store each nonzero point by its affine y-coordinate and index.

- If W_i=O, return [−r−i]P.
- If two distinct points have the same y-coordinate, their x-coordinates
  differ by β or β². Determine θ∈{λ,λ²} with W_i=[θ]W_j and set

      d = (θ(r+j)−(r+i))/(1−θ).

  Verify [d]G=P and return [d]P.

All divisions are in F_q. The denominator is nonzero. The collision
identity proves d=a modulo q, so the returned point is [a²]G.
No access to a square-DH oracle or factor-base logarithms is used.

The y key is an order-three orbit key; it is not a map defining a random
walk on a quotient. Using y² instead detects the larger six-element orbit
and may create additional successes, beyond the exact count below.

## Exact success probability

For a fixed ordered pair (i,j), the equation W_i=[λ]W_j is equivalent to

    r = (λj−i)/(1−λ) − a.

The N×N grid of these shifts is injective when 3(N−1)²<q. Indeed, a
collision of grid values gives integers d,e with |d|,|e|≤N−1 and
d=λe modulo q. Hence q divides d²+de+e². But

    0 ≤ d²+de+e² ≤ 3(N−1)² < q,

forcing d=e=0. The diagonal pairs i=j are exactly the zero-point events.
The off-diagonal pairs are detected by the repeated-y search. Therefore,
for every fixed input P, the block succeeds with probability exactly

    ε = N²/q.

An inverse-order collision W_i=[λ²]W_j is counted by reversing (i,j).
There is no extra factor of two. Independent shifts repeat this
constant-probability procedure, and point verification protects acceptance.

## Costs and scope of the Lean proof

A block uses O(N+log q) group operations and O(N) point/index storage.
Projective generation followed by batch normalization costs O(N) field
operations plus an inversion, with the usual treatment of identity points.
Sorting the ordinate keys adds O(N log N) word comparisons; an indexed
hash table offers expected linear word work under its usual hashing model.
These implementation bounds are written accounting, not formalized code.

Taking N=floor(sqrt((q−1)/3))+1 makes success approach 1/3 and gives
expected O(sqrt(q)) group operations, with logarithmic bit-cost factors
and square-root memory. Smaller N gives a success/work tradeoff of
N²/q per block and about q/N generated points in expectation, plus
the charged starting multiplication for each block.

The formal pieces are:

- [SqDHOrbitBlock.lean](../lean/SqDHOrbitBlock.lean): integer norm bounds,
  modular injectivity, and exactly N² successful shifts.
- [SqDHJZeroOrbit.lean](../lean/SqDHJZeroOrbit.lean): repeated ordinate and
  squared-ordinate orbit identities on y²=x³+b.
- [SqDHOrbitCollision.lean](../lean/SqDHOrbitCollision.lean): point recovery,
  degenerate collisions, six-element orbit cardinality, and a checked
  recovery function that verifies the collision before producing output.

The concrete curve's group-law/automorphism specialization, the hash/sort
implementation, and the composed runtime remain outside these local
proofs. The exact finite success count needs no random-walk heuristic.
Standard rho estimates for automorphism quotients require their separate
walk analysis; the negation-map literature documents why cycle handling
cannot simply be omitted. [Bernstein–Lange–Schwabe](https://www.iacr.org/archive/pkc2011/65710132/65710132.pdf).
