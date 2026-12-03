import Mathlib

/-!
Coordinate certificates for the six automorphisms of a j=0 affine model.
These are algebraic orbit-key identities, not a proof of random-walk mixing
or a construction of a canonical representative. The coordinate field here
is separate from the subgroup scalar field in SqDHOrbitCollision.
-/
namespace SqDH.JZeroOrbit

variable {F : Type*} [Field F]

theorem cube_root (β : F) (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  linear_combination (β - 1) * hβ

theorem cubic_factor (β x X : F) (hβ : β ^ 2 + β + 1 = 0) :
    (x - X) * (x - β * X) * (x - β ^ 2 * X) = x ^ 3 - X ^ 3 := by
  have h3 := cube_root β hβ
  linear_combination (-X * x ^ 2 + X ^ 2 * x) * hβ +
    (X ^ 2 * x - X ^ 3) * h3

theorem same_cube_iff (β x X : F) (hβ : β ^ 2 + β + 1 = 0) :
    x ^ 3 = X ^ 3 ↔ x = X ∨ x = β * X ∨ x = β ^ 2 * X := by
  have h3 := cube_root β hβ
  constructor
  · intro h
    have hz : (x - X) * (x - β * X) * (x - β ^ 2 * X) = 0 := by
      rw [cubic_factor β x X hβ, h, sub_self]
    rcases mul_eq_zero.mp hz with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · exact Or.inl (sub_eq_zero.mp hz)
      · exact Or.inr (Or.inl (sub_eq_zero.mp hz))
    · exact Or.inr (Or.inr (sub_eq_zero.mp hz))
  · rintro (rfl | rfl | rfl)
    · rfl
    · simp [mul_pow, h3]
    · have h6 : (β ^ 2) ^ 3 = 1 := by
        calc
          (β ^ 2) ^ 3 = (β ^ 3) ^ 2 := by ring
          _ = 1 := by rw [h3]; simp
      simp [mul_pow, h6]

/-- Equality of y-squared is exactly equality up to the six displayed
coordinate automorphisms, with harmless duplicates at exceptional points. -/
theorem ordinate_key_iff
    (β b x y X Y : F)
    (hβ : β ^ 2 + β + 1 = 0)
    (on_first : y ^ 2 = x ^ 3 + b)
    (on_second : Y ^ 2 = X ^ 3 + b) :
    y ^ 2 = Y ^ 2 ↔
      (x = X ∨ x = β * X ∨ x = β ^ 2 * X) ∧ (y = Y ∨ y = -Y) := by
  constructor
  · intro h
    constructor
    · apply (same_cube_iff β x X hβ).mp
      linear_combination on_second - on_first + h
    · exact sq_eq_sq_iff_eq_or_eq_neg.mp h
  · rintro ⟨_, hy⟩
    exact sq_eq_sq_iff_eq_or_eq_neg.mpr hy

/-- A repeated affine ordinate detects the order-three orbit directly.
This is a collision key for a finite block, not a quotient-walk map. -/
theorem same_ordinate_iff
    (β b x y X Y : F)
    (hβ : β ^ 2 + β + 1 = 0)
    (on_first : y ^ 2 = x ^ 3 + b)
    (on_second : Y ^ 2 = X ^ 3 + b) :
    y = Y ↔
      (x = X ∨ x = β * X ∨ x = β ^ 2 * X) ∧ y = Y := by
  constructor
  · intro h
    refine ⟨?_, h⟩
    apply (same_cube_iff β x X hβ).mp
    rw [h] at on_first
    linear_combination on_second - on_first
  · exact And.right

/-- All six coordinate transformations preserve the affine curve. -/
theorem transformed_on_curve
    (β b X Y : F) (hβ : β ^ 2 + β + 1 = 0)
    (on_curve : Y ^ 2 = X ^ 3 + b)
    (x y : F) (hx : x = X ∨ x = β * X ∨ x = β ^ 2 * X)
    (hy : y = Y ∨ y = -Y) :
    y ^ 2 = x ^ 3 + b := by
  have hc := (same_cube_iff β x X hβ).mpr hx
  have hs : y ^ 2 = Y ^ 2 := sq_eq_sq_iff_eq_or_eq_neg.mpr hy
  rw [hs, hc, on_curve]

/-- Equality of squared scalar outputs permits only the sign ambiguity.
Order-three automorphisms need a known output correction; their outputs
are not all identical. -/
theorem same_scalar_square_iff (a c : F) :
    a ^ 2 = c ^ 2 ↔ a = c ∨ a = -c :=
  sq_eq_sq_iff_eq_or_eq_neg

end SqDH.JZeroOrbit

#print axioms SqDH.JZeroOrbit.ordinate_key_iff
#print axioms SqDH.JZeroOrbit.same_ordinate_iff
#print axioms SqDH.JZeroOrbit.transformed_on_curve
#print axioms SqDH.JZeroOrbit.same_scalar_square_iff
