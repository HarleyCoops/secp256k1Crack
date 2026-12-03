import Mathlib
open scoped BigOperators

/-!
Prime-order target-labelled dependency extraction. These algebraic and
finite-counting statements do not find relations or a kernel vector.
Conditional independence after the acceptance/stopping rule is a separate
sampling interface; coefficients must not be selected using the v-labels.
-/
namespace SqDH.TargetDependency

theorem dependency_point_relation
    {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype I] [Fintype J]
    (C : I → J → K) (u v coeff : I → K) (F : J → E) (G P : E)
    (rows : ∀ i, (∑ j, C i j • F j) = u i • G + v i • P)
    (kernel : ∀ j, (∑ i, coeff i * C i j) = 0) :
    (∑ i, coeff i * u i) • G + (∑ i, coeff i * v i) • P = 0 := by
  calc
    _ = ∑ i, coeff i • (u i • G + v i • P) := by
      simp only [Finset.sum_smul, smul_add, smul_smul, Finset.sum_add_distrib]
    _ = ∑ i, coeff i • (∑ j, C i j • F j) := by simp only [rows]
    _ = ∑ i, ∑ j, (coeff i * C i j) • F j := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ j, ∑ i, (coeff i * C i j) • F j := Finset.sum_comm
    _ = ∑ j, (∑ i, coeff i * C i j) • F j := by simp only [Finset.sum_smul]
    _ = 0 := by simp only [kernel, zero_smul, Finset.sum_const_zero]

theorem dependency_scalar_point
    {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype I] [Fintype J]
    (C : I → J → K) (u v coeff : I → K) (F : J → E) (G P : E)
    (rows : ∀ i, (∑ j, C i j • F j) = u i • G + v i • P)
    (kernel : ∀ j, (∑ i, coeff i * C i j) = 0)
    (denominator_ne : (∑ i, coeff i * v i) ≠ 0) :
    (-(∑ i, coeff i * u i) / (∑ i, coeff i * v i)) • G = P := by
  have relation := dependency_point_relation C u v coeff F G P rows kernel
  have separated :
      (∑ i, coeff i * v i) • P = (-(∑ i, coeff i * u i)) • G := by
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_right relation
  have divided := congrArg (fun x : E => (∑ i, coeff i * v i)⁻¹ • x) separated
  simp only [smul_smul, inv_mul_cancel₀ denominator_ne, one_smul] at divided
  simpa only [div_eq_mul_inv, mul_comm] using divided.symm

theorem dependency_square
    {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype I] [Fintype J]
    (C : I → J → K) (u v coeff : I → K) (F : J → E) (G P : E) (a : K)
    (input : P = a • G)
    (rows : ∀ i, (∑ j, C i j • F j) = u i • G + v i • P)
    (kernel : ∀ j, (∑ i, coeff i * C i j) = 0)
    (denominator_ne : (∑ i, coeff i * v i) ≠ 0) :
    (-(∑ i, coeff i * u i) / (∑ i, coeff i * v i)) • P = (a ^ 2) • G := by
  have verified := dependency_scalar_point C u v coeff F G P rows kernel denominator_ne
  calc
    _ = (-(∑ i, coeff i * u i) / (∑ i, coeff i * v i)) • (a • G) := by rw [input]
    _ = a • ((-(∑ i, coeff i * u i) / (∑ i, coeff i * v i)) • G) := by
      rw [smul_smul, smul_smul, mul_comm]
    _ = a • P := by rw [verified]
    _ = (a ^ 2) • G := by rw [input, smul_smul, pow_two]

def labelShear {K : Type*} [Field K] (a : K) : (K × K) ≃ (K × K) where
  toFun uv := (uv.1 + a * uv.2, uv.2)
  invFun rv := (rv.1 - a * rv.2, rv.2)
  left_inv := by
    rintro ⟨u, v⟩
    simp
  right_inv := by
    rintro ⟨r, v⟩
    simp

theorem label_target_identity
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (G P : E) (a u v : K) (input : P = a • G) :
    u • G + v • P = (u + a * v) • G := by
  rw [input]
  module

theorem dot_surjective
    {K I : Type*} [Field K] [Fintype I]
    (coeff : I → K) (j : I) (coefficient_ne : coeff j ≠ 0) :
    Function.Surjective (fun v : I → K => ∑ i, coeff i * v i) := by
  classical
  intro t
  refine ⟨Pi.single j (t / coeff j), ?_⟩
  change coeff ⬝ᵥ Pi.single j (t / coeff j) = t
  rw [dotProduct_single]
  field_simp [coefficient_ne]

/-- Every scalar has exactly the same number of label vectors above it.
Use this only after fixing coefficients independently of the random labels. -/
theorem dot_fiber_card
    {K I : Type*} [Field K] [Fintype K] [Fintype I] [DecidableEq I] [DecidableEq K]
    (coeff : I → K) (j : I) (coefficient_ne : coeff j ≠ 0) (t : K) :
    ((Finset.univ : Finset (I → K)).filter
      (fun v => (∑ i, coeff i * v i) = t)).card =
        Fintype.card K ^ (Fintype.card I - 1) := by
  classical
  let f : (I → K) →+ K := {
    toFun := fun v => ∑ i, coeff i * v i
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add, Finset.sum_add_distrib]
  }
  have onto : Function.Surjective f := dot_surjective coeff j coefficient_ne
  have uniform (y : K) :
      ((Finset.univ : Finset (I → K)).filter (fun v => f v = y)).card =
        ((Finset.univ : Finset (I → K)).filter (fun v => f v = t)).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (onto y) (onto t)
  have partition := Finset.card_eq_sum_card_fiberwise
    (f := f) (s := (Finset.univ : Finset (I → K))) (t := (Finset.univ : Finset K))
    (by intro x hx; exact Finset.mem_univ _)
  have total :
      Fintype.card K ^ Fintype.card I =
        Fintype.card K *
          ((Finset.univ : Finset (I → K)).filter (fun v => f v = t)).card := by
    simpa [Fintype.card_fun, uniform] using partition
  have index_positive : 1 ≤ Fintype.card I :=
    Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr ⟨j⟩)
  have field_positive : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  apply mul_left_cancel₀ (a := Fintype.card K) (Nat.ne_of_gt field_positive)
  calc
    Fintype.card K *
        ((Finset.univ : Finset (I → K)).filter
          (fun v => (∑ i, coeff i * v i) = t)).card =
        Fintype.card K ^ Fintype.card I := total.symm
    _ = Fintype.card K ^ ((Fintype.card I - 1) + 1) := by
      congr 1
      omega
    _ = Fintype.card K * Fintype.card K ^ (Fintype.card I - 1) := by
      rw [pow_succ, mul_comm]

end SqDH.TargetDependency

#print axioms SqDH.TargetDependency.dependency_square
#print axioms SqDH.TargetDependency.labelShear
#print axioms SqDH.TargetDependency.label_target_identity
#print axioms SqDH.TargetDependency.dot_surjective
#print axioms SqDH.TargetDependency.dot_fiber_card
