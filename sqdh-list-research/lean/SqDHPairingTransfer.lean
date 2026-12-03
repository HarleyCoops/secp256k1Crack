import Mathlib

/-!
Exact squared-point recovery through an injective linear map.

A fixed-argument pairing can be represented by `φ` after viewing its target
group additively. This file assumes linearity and injectivity; it does not
construct a pairing, instantiate BN254, prove primality, produce a discrete
logarithm, or establish any running-time or NFS probability bound.

The checked list wrapper accepts an optional scalar only when its target
logarithm equation passes. Every returned point is then the requested square.
No nonzero-generator hypothesis is needed for this output-correctness result.
-/

namespace SqDH.PairingTransfer

variable {K E T : Type*} [Field K]
  [AddCommGroup E] [Module K E] [AddCommGroup T] [Module K T]

/-- A target logarithm equation is equivalent to its source-group equation. -/
theorem target_log_iff
    (φ : E →ₗ[K] T) (injective : Function.Injective φ)
    (G P : E) (d : K) :
    d • φ G = φ P ↔ d • G = P := by
  constructor
  · intro h
    apply injective
    simpa only [map_smul] using h
  · intro h
    simpa only [map_smul] using congrArg φ h

/-- A verified target logarithm recovers the source point with the same scalar. -/
theorem target_log_source
    (φ : E →ₗ[K] T) (injective : Function.Injective φ)
    (G P : E) (d : K) (targetLog : d • φ G = φ P) :
    d • G = P :=
  (target_log_iff φ injective G P d).mp targetLog

/-- Applying the recovered scalar to the input point gives the squared point. -/
theorem target_log_square
    (φ : E →ₗ[K] T) (injective : Function.Injective φ)
    (G P : E) (a d : K)
    (input : P = a • G) (targetLog : d • φ G = φ P) :
    d • P = (a ^ 2) • G := by
  have source := target_log_source φ injective G P d targetLog
  calc
    d • P = d • (a • G) := by rw [input]
    _ = a • (d • G) := by rw [smul_smul, smul_smul, mul_comm d a]
    _ = a • P := by rw [source]
    _ = (a ^ 2) • G := by rw [input, smul_smul, pow_two]

/-- Empty on missing/rejected scalar; otherwise the checked squared-point candidate. -/
def checkedCandidates [DecidableEq T]
    (φ : E →ₗ[K] T) (G P : E) (candidate : Option K) : List E :=
  match candidate with
  | none => []
  | some d => if d • φ G = φ P then [d • P] else []

theorem checkedCandidates_length_le_one [DecidableEq T]
    (φ : E →ₗ[K] T) (G P : E) (candidate : Option K) :
    (checkedCandidates φ G P candidate).length ≤ 1 := by
  cases candidate with
  | none => simp [checkedCandidates]
  | some d =>
    by_cases h : d • φ G = φ P <;> simp [checkedCandidates, h]

/-- A passing candidate yields precisely the desired singleton. -/
theorem checkedCandidates_eq_singleton [DecidableEq T]
    (φ : E →ₗ[K] T) (injective : Function.Injective φ)
    (G P : E) (a d : K)
    (input : P = a • G) (targetLog : d • φ G = φ P) :
    checkedCandidates φ G P (some d) = [(a ^ 2) • G] := by
  simp only [checkedCandidates, ite_eq_left targetLog,
    target_log_square φ injective G P a d input targetLog]

/-- Every list element is correct, even if the supplied scalar is arbitrary. -/
theorem checkedCandidates_sound [DecidableEq T]
    (φ : E →ₗ[K] T) (injective : Function.Injective φ)
    (G P : E) (a : K) (candidate : Option K) (input : P = a • G)
    (S : E) (member : S ∈ checkedCandidates φ G P candidate) :
    S = (a ^ 2) • G := by
  cases candidate with
  | none => simp [checkedCandidates] at member
  | some d =>
    by_cases h : d • φ G = φ P
    · rw [checkedCandidates_eq_singleton φ injective G P a d input h] at member
      simpa only [List.mem_singleton] using member
    · simp [checkedCandidates, h] at member

/-- A rejected target equation contributes no candidate point. -/
theorem checkedCandidates_eq_nil_of_rejected [DecidableEq T]
    (φ : E →ₗ[K] T) (G P : E) (d : K)
    (rejected : d • φ G ≠ φ P) :
    checkedCandidates φ G P (some d) = [] := by
  simp [checkedCandidates, rejected]

/-- The actual input scalar always passes the check. -/
theorem checkedCandidates_complete [DecidableEq T]
    (φ : E →ₗ[K] T) (injective : Function.Injective φ)
    (G P : E) (a : K) (input : P = a • G) :
    checkedCandidates φ G P (some a) = [(a ^ 2) • G] := by
  apply checkedCandidates_eq_singleton φ injective G P a a input
  simp only [input, map_smul]

end SqDH.PairingTransfer

#print axioms SqDH.PairingTransfer.target_log_iff
#print axioms SqDH.PairingTransfer.target_log_source
#print axioms SqDH.PairingTransfer.target_log_square
#print axioms SqDH.PairingTransfer.checkedCandidates_length_le_one
#print axioms SqDH.PairingTransfer.checkedCandidates_eq_singleton
#print axioms SqDH.PairingTransfer.checkedCandidates_sound
#print axioms SqDH.PairingTransfer.checkedCandidates_eq_nil_of_rejected
#print axioms SqDH.PairingTransfer.checkedCandidates_complete
