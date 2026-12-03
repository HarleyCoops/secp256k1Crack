# Square-Diffie–Hellman list research

This repository studies recovery of `[a²]G` from `P = [a]G` in a cyclic group of prime order `q`.

## The stated 2/5 exponent

The [asymmetric factor-base construction](notes/asymmetric-cycle-recovery.md) claims expected work `q^(2/(m+2)+o(1))` for fixed arity `m ≥ 3`, conditional on a fully charged weighted contraction cost of `q^o(1)`. At `m = 3`, this is `q^(2/5+o(1))`. The comparison with the symmetric `1/2` exponent is within the construction's stated cost model.

The construction uses two large factor bases as the vertices of a bipartite graph. Short cycles cancel their columns, leaving smaller factor-base columns for sparse recovery. The [construction note](notes/asymmetric-cycle-recovery.md) gives the sampling, cycle, recovery, success-probability, and charged-cost arguments.

The note states that the affine hash variance, weighted singleton readout, and cycle-label transfer have Lean checks. Its joint probability and runtime arguments are written mathematics. The claimed exponent assumes the weighted contractor, including setup, precision, local entries, point arithmetic, and bit operations, meets the stated `q^o(1)` cost. The repository does not establish a finite-size cost for that contractor or a practical secp256k1 speedup. See the [concrete engine audit](notes/concrete-engine-cost-audit.md).

The [secp256k1 sampling ledger](lean/SqDHSecp256k1Ledger.lean) checks integer choices for a conservative arity-three batch. The [asymmetric cost file](lean/SqDHAsymmetricCost.lean) checks the exponent inequalities in the stated model. Neither is a formalized theorem for the complete algorithm's runtime.
