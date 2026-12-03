# Checked source slice for parsimonious decomposition

`bochum-de03d4b7/lean` preserves 22 source/metadata blobs from
`bochum-crypto/subexponential-ecdl`, commit
`de03d4b7e49c94086d2132d87af71a3fbb7b528d`. Each Git blob hash was verified
against the fetched bytes; provenance is in
[bochum-parsimony-sources.json](../validation/bochum-parsimony-sources.json).
This is the dependency closure needed for the encoding extension, not a
checkout or rebuild of the entire upstream ECDLP development.
From a new Git checkout, run `python3 hydrate_upstream.py` at the root.
The script fetches the pinned files, checks both source hashes, and applies
the tracked [overlay patch](bochum-port.patch). Materialized dependencies
are ignored in Git. The new Lean modules are tracked directly.

`bochum-port` is the working local extension. Its 25-module closure checks
with Lean 4.37.0-rc1 and the existing cached Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The upstream metadata requested
Lean/Mathlib 4.34.1. The local results are recorded in
[bochum-port-results.json](../validation/bochum-port-results.json).

The substantive changes are:

- [Master/DecompNetwork.lean](bochum-port/ECDLog/Master/DecompNetwork.lean)
  proves uniqueness of the five canonical hash words and of intermediate
  point sums, strengthens the corresponding encodings to parsimonious
  encodings, and retains the original symbolic edge/degree formulas. It
  also identifies Boolean contraction with the ordered decomposition count.
  The construction accepts a threshold per slot, and constant thresholds
  give the previous interface.
- [EC/ParsimoniousDecomp.lean](bochum-port/ECDLog/EC/ParsimoniousDecomp.lean)
  applies that construction to the actual Mathlib curve points and the
  upstream parsimonious point-addition encoding, through an injective
  numbered bit representation.
- [BTN/WeightedReadout.lean](bochum-port/ECDLog/BTN/WeightedReadout.lean)
  assigns each visible bit to an incident vertex, proves locality of the
  weighted entries on the identical graph, and reindexes the actual
  contraction by its uniquely extended witness words. Over dual numbers
  with coefficients modulo `2^(B+1)`, the count never wraps; when it is one,
  decoding the first coefficient gives a word in the represented language.
- [EC/SingletonReadout.lean](bochum-port/ECDLog/EC/SingletonReadout.lean)
  numbers the tuple interface and preserves the original graph. When the
  modular count is one, the decoded word represents the unique actual
  ordered tuple, with membership in each slot's base and the correct sum.
- [Master/SparseHashMoments.lean](bochum-port/ECDLog/Master/SparseHashMoments.lean)
  proves the affine factor-base mean and variance from the exact upstream
  single and pair counts, and lifts the variance to the actual product
  seed with slot-dependent thresholds.
- [VerifyParsimony.lean](bochum-port/ECDLog/VerifyParsimony.lean) prints the
  axioms of the principal new interface theorems. Only `propext`,
  `Classical.choice` and `Quot.sound` occur.
- `EC/AddSystem.lean` removes one unused tactic alternative reported by
  the newer linter. The mathematical statement and proof obligations are
  unchanged. All other copied dependency modules retain their source bytes.

`hashConst` now selects the stronger existence theorem. Its explicit
construction uses the same constant expression as the former proof; this
does not identify the old noncomputably chosen numerical witness with the
new one or provide a numerical contraction-cost comparison.

Run `python3 check_upstream.py` from the directory above this one. The script
uses the sibling cached Mathlib project, builds dependency modules in the
system temporary directory, and caches successful checks by source and
dependency hashes. It performs proof compilation only. Paths can be
overridden with `--project`, `--lean` and `--build`.

This closes the unique-extension and Boolean-count interfaces needed by
[bounded-fiber extraction](../notes/bounded-fiber-extraction.md), and the
weighted network-to-singleton-readout interface used by the
[sparse-factor-base construction](../notes/sparse-factor-base-balance.md)
and the [asymmetric construction](../notes/asymmetric-cycle-recovery.md).
The two-witness variant needs a second moment and is not the dual-number
network theorem proved here. Local entry evaluation costs, the sampling
process, and runtime have not been composed into one checked theorem.
No external fast tensor-contraction implementation is included or executed.
