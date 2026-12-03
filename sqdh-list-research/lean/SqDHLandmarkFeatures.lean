import Mathlib

/-!
Conditional direct reconstruction of a square feature from public landmark
features. Scalar monoid S and output field K are separate. No low-rank
theorem or efficient spanning-set discovery is assumed as a new axiom.
-/

open scoped BigOperators Matrix

namespace SqDH.LandmarkFeatures

variable {S K I : Type*} [CommMonoid S] [Field K] [Fintype I]

def landmarkMatrix (f : S → K) (t : I → S) : Matrix I I K :=
  fun i j => f (t i * t j)

def featureVector (f : S → K) (t : I → S) (a : S) : I → K :=
  fun i => f (t i * a)

def RowSpannedByLandmarks (f : S → K) (t : I → S) (a : S) : Prop :=
  ∃ c : I → K, ∀ b : S, f (a*b) = ∑ i, c i * f (t i*b)

omit [Field K] [Fintype I] in
theorem landmarkMatrix_transpose (f : S → K) (t : I → S) :
    (landmarkMatrix f t)ᵀ = landmarkMatrix f t := by
  ext i j
  exact congrArg f (mul_comm (t j) (t i))

theorem feature_eq_mulVec_of_row_span
    (f : S → K) (t : I → S) (a : S) (c : I → K)
    (span : ∀ b : S, f (a*b) = ∑ i, c i * f (t i*b)) :
    landmarkMatrix f t *ᵥ c = featureVector f t a := by
  funext j
  change (∑ i, f (t j*t i) * c i) = f (t j*a)
  calc
    (∑ i, f (t j*t i) * c i) = ∑ i, c i * f (t i*t j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (t j) (t i), mul_comm (f (t i*t j)) (c i)]
    _ = f (a*t j) := (span (t j)).symm
    _ = f (t j*a) := congrArg f (mul_comm a (t j))

theorem square_eq_dot_of_row_span
    (f : S → K) (t : I → S) (a : S) (c : I → K)
    (span : ∀ b : S, f (a*b) = ∑ i, c i * f (t i*b)) :
    f (a^2) = c ⬝ᵥ featureVector f t a := by
  simpa only [pow_two, dotProduct, featureVector] using span a

/-- Symmetry makes every solution sufficient, even when A is singular. -/
theorem square_feature_from_solution
    (f : S → K) (t : I → S) (a : S)
    (span : RowSpannedByLandmarks f t a) (d : I → K)
    (solution : landmarkMatrix f t *ᵥ d = featureVector f t a) :
    f (a^2) = featureVector f t a ⬝ᵥ d := by
  obtain ⟨c,hc⟩ := span
  have hcSolve := feature_eq_mulVec_of_row_span f t a c hc
  calc
    f (a^2) = c ⬝ᵥ featureVector f t a :=
      square_eq_dot_of_row_span f t a c hc
    _ = c ⬝ᵥ landmarkMatrix f t *ᵥ d := by rw [solution]
    _ = d ⬝ᵥ landmarkMatrix f t *ᵥ c := by
      have h := Matrix.dotProduct_transpose_mulVec (landmarkMatrix f t) c d
      rw [landmarkMatrix_transpose] at h
      exact h
    _ = d ⬝ᵥ featureVector f t a := by rw [hcSolve]
    _ = featureVector f t a ⬝ᵥ d := dotProduct_comm _ _

theorem square_feature_from_inverse [DecidableEq I]
    (f : S → K) (t : I → S) (a : S)
    (span : RowSpannedByLandmarks f t a)
    (invertible : (landmarkMatrix f t).det ≠ 0) :
    f (a^2) =
      featureVector f t a ⬝ᵥ
        ((landmarkMatrix f t)⁻¹ *ᵥ featureVector f t a) := by
  apply square_feature_from_solution f t a span
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr invertible),
    Matrix.one_mulVec]

end SqDH.LandmarkFeatures

#print axioms SqDH.LandmarkFeatures.square_feature_from_solution
#print axioms SqDH.LandmarkFeatures.square_feature_from_inverse
