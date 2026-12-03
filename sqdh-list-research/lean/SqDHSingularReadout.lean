import Mathlib
open scoped BigOperators

/-!
Scalar-only singular readout for target-labelled relations. A genuine
row annihilator with zero constant coefficient gives a left dependency.
Recovering that row annihilator from scalar moments is probabilistic;
it is not implied by an arbitrary fitted recurrence. The final candidate
checker is sound without any recurrence assumption.
-/
namespace SqDH.SingularReadout

def shiftedFunctional
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K) :
    V →ₗ[K] K :=
  ∑ i : Fin d, coeff i • (out.comp (T ^ (i : ℕ)))

@[simp] theorem shiftedFunctional_apply
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K) (x : V) :
    shiftedFunctional T out coeff x =
      ∑ i : Fin d, coeff i * out ((T ^ (i : ℕ)) x) := by
  simp [shiftedFunctional, LinearMap.sum_apply, smul_eq_mul]

theorem shiftedFunctional_comp_eq_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K)
    (annihilator : ∀ x : V,
      (∑ i : Fin d, coeff i * out ((T ^ ((i : ℕ) + 1)) x)) = 0) :
    (shiftedFunctional T out coeff).comp T = 0 := by
  ext x
  change shiftedFunctional T out coeff (T x) = 0
  rw [shiftedFunctional_apply]
  simpa only [pow_succ, mul_apply_eq_comp] using annihilator x

theorem shiftedFunctional_range_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K)
    (annihilator : ∀ x : V,
      (∑ i : Fin d, coeff i * out ((T ^ ((i : ℕ) + 1)) x)) = 0)
    (x : V) (in_range : x ∈ LinearMap.range T) :
    shiftedFunctional T out coeff x = 0 := by
  obtain ⟨y, rfl⟩ := in_range
  exact LinearMap.congr_fun
    (shiftedFunctional_comp_eq_zero T out coeff annihilator) y

theorem shifted_ratio_eq
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K)
    (u v : V) (a : K)
    (annihilator : ∀ x : V,
      (∑ i : Fin d, coeff i * out ((T ^ ((i : ℕ) + 1)) x)) = 0)
    (target_relation : u + a • v ∈ LinearMap.range T)
    (denominator_ne : shiftedFunctional T out coeff v ≠ 0) :
    -(shiftedFunctional T out coeff u) /
      shiftedFunctional T out coeff v = a := by
  have relation := shiftedFunctional_range_zero T out coeff annihilator
    (u + a • v) target_relation
  simp only [map_add, map_smul, smul_eq_mul] at relation
  apply (div_eq_iff denominator_ne).mpr
  linear_combination -relation

theorem shifted_square
    {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K)
    (u v : V) (G P : E) (a : K) (input : P = a • G)
    (annihilator : ∀ x : V,
      (∑ i : Fin d, coeff i * out ((T ^ ((i : ℕ) + 1)) x)) = 0)
    (target_relation : u + a • v ∈ LinearMap.range T)
    (denominator_ne : shiftedFunctional T out coeff v ≠ 0) :
    (-(shiftedFunctional T out coeff u) /
      shiftedFunctional T out coeff v) • P = (a ^ 2) • G := by
  rw [shifted_ratio_eq T out coeff u v a annihilator target_relation denominator_ne,
    input, smul_smul, pow_two]

theorem output_factors_of_nonzero_constant
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K)
    (h0 : K) (coeff : Fin d → K) (constant_ne : h0 ≠ 0)
    (annihilator : ∀ x : V,
      h0 * out x + ∑ i : Fin d, coeff i * out ((T ^ ((i : ℕ) + 1)) x) = 0) :
    ∃ row : V →ₗ[K] K, out = row.comp T := by
  refine ⟨(-h0⁻¹) • shiftedFunctional T out coeff, ?_⟩
  ext x
  change out x = (-h0⁻¹) * shiftedFunctional T out coeff (T x)
  have relation :
      h0 * out x + shiftedFunctional T out coeff (T x) = 0 := by
    simpa only [shiftedFunctional_apply, pow_succ, mul_apply_eq_comp] using annihilator x
  have product := eq_neg_of_add_eq_zero_left relation
  calc
    out x = h0⁻¹ * (h0 * out x) := by
      rw [← mul_assoc, inv_mul_cancel₀ constant_ne, one_mul]
    _ = h0⁻¹ * (-shiftedFunctional T out coeff (T x)) := by rw [product]
    _ = (-h0⁻¹) * shiftedFunctional T out coeff (T x) := by ring

/-- Scalar minimality is explicit; short fitted data alone do not supply it. -/
theorem scalar_division_denominator_ne
    {K : Type*} [Field K] {d : ℕ}
    (sequence : ℕ → K) (coeff : Fin d → K) (coeff_ne : coeff ≠ 0)
    (recurrence : ∀ k : ℕ,
      (∑ i : Fin d, coeff i * sequence (k + (i : ℕ) + 1)) = 0)
    (minimal : ∀ lower : Fin d → K, lower ≠ 0 →
      ∃ k : ℕ, (∑ i : Fin d, lower i * sequence (k + (i : ℕ))) ≠ 0) :
    (∑ i : Fin d, coeff i * sequence (i : ℕ)) ≠ 0 := by
  intro denominator_zero
  obtain ⟨k, witness⟩ := minimal coeff coeff_ne
  apply witness
  cases k with
  | zero => simpa only [zero_add] using denominator_zero
  | succ k =>
      simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using recurrence k

theorem shiftedFunctional_apply_ne_zero
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K)
    (v : V) (coeff : Fin d → K) (coeff_ne : coeff ≠ 0)
    (recurrence : ∀ k : ℕ,
      (∑ i : Fin d, coeff i * out ((T ^ (k + (i : ℕ) + 1)) v)) = 0)
    (minimal : ∀ lower : Fin d → K, lower ≠ 0 →
      ∃ k : ℕ, (∑ i : Fin d, lower i * out ((T ^ (k + (i : ℕ))) v)) ≠ 0) :
    shiftedFunctional T out coeff v ≠ 0 := by
  simpa only [shiftedFunctional_apply] using
    scalar_division_denominator_ne (fun k => out ((T ^ k) v))
      coeff coeff_ne recurrence minimal

/-- Factor logarithms are chosen only as existential witnesses in this proof. -/
theorem point_rows_target_in_range
    {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype J]
    (C : Matrix I J K) (u v : I → K) (F : J → E) (G P : E) (a : K)
    (generator_ne : G ≠ 0) (input : P = a • G)
    (factor_span : ∀ j, F j ∈ Submodule.span K ({G} : Set E))
    (rows : ∀ i, (∑ j, C i j • F j) = u i • G + v i • P) :
    u + a • v ∈ LinearMap.range C.mulVecLin := by
  classical
  choose z representation using fun j => Submodule.mem_span_singleton.mp (factor_span j)
  refine ⟨z, ?_⟩
  ext i
  apply smul_left_injective K generator_ne
  calc
    (C.mulVecLin z i) • G = ∑ j, C i j • F j := by
      change (∑ j, C i j * z j) • G = _
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← representation j, smul_smul]
    _ = u i • G + v i • P := rows i
    _ = (u + a • v) i • G := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [input]
      module

theorem shifted_square_of_point_rows
    {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype J] {d : ℕ}
    (C : Matrix I J K) (T : Module.End K (I → K))
    (out : (I → K) →ₗ[K] K) (coeff : Fin d → K)
    (u v : I → K) (F : J → E) (G P : E) (a : K)
    (generator_ne : G ≠ 0) (input : P = a • G)
    (factor_span : ∀ j, F j ∈ Submodule.span K ({G} : Set E))
    (rows : ∀ i, (∑ j, C i j • F j) = u i • G + v i • P)
    (ranges : LinearMap.range T = LinearMap.range C.mulVecLin)
    (annihilator : ∀ x : I → K,
      (∑ i : Fin d, coeff i * out ((T ^ ((i : ℕ) + 1)) x)) = 0)
    (denominator_ne : shiftedFunctional T out coeff v ≠ 0) :
    (-(shiftedFunctional T out coeff u) /
      shiftedFunctional T out coeff v) • P = (a ^ 2) • G := by
  apply shifted_square T out coeff u v G P a input annihilator _ denominator_ne
  rw [ranges]
  exact point_rows_target_in_range C u v F G P a generator_ne input factor_span rows

def checkedMomentCandidate
    {K E : Type*} [Field K] [DecidableEq K]
    [AddCommGroup E] [Module K E] [DecidableEq E] {d : ℕ}
    (G P : E) (coeff numeratorMoments denominatorMoments : Fin d → K) : Option E :=
  let numerator := ∑ i, coeff i * numeratorMoments i
  let denominator := ∑ i, coeff i * denominatorMoments i
  let candidate := -numerator / denominator
  if denominator ≠ 0 ∧ candidate • G = P then some (candidate • P) else none

/-- The final point check is sound even on an unlucky scalar-recurrence fit. -/
theorem checkedMomentCandidate_sound
    {K E : Type*} [Field K] [DecidableEq K]
    [AddCommGroup E] [Module K E] [DecidableEq E] {d : ℕ}
    (G P Q : E) (a : K) (coeff numeratorMoments denominatorMoments : Fin d → K)
    (input : P = a • G)
    (returned : checkedMomentCandidate G P coeff numeratorMoments denominatorMoments = some Q) :
    Q = (a ^ 2) • G := by
  unfold checkedMomentCandidate at returned
  dsimp only at returned
  split_ifs at returned with checked
  have output := Option.some.inj returned
  let candidate := -(∑ i, coeff i * numeratorMoments i) /
    (∑ i, coeff i * denominatorMoments i)
  have verified : candidate • G = P := checked.2
  rw [← output]
  change candidate • P = (a ^ 2) • G
  calc
    candidate • P = candidate • (a • G) := by rw [input]
    _ = a • (candidate • G) := by rw [smul_smul, smul_smul, mul_comm]
    _ = a • P := by rw [verified]
    _ = (a ^ 2) • G := by rw [input, smul_smul, pow_two]

end SqDH.SingularReadout

#print axioms SqDH.SingularReadout.shiftedFunctional_comp_eq_zero
#print axioms SqDH.SingularReadout.shifted_ratio_eq
#print axioms SqDH.SingularReadout.output_factors_of_nonzero_constant
#print axioms SqDH.SingularReadout.scalar_division_denominator_ne
#print axioms SqDH.SingularReadout.shifted_square_of_point_rows
#print axioms SqDH.SingularReadout.checkedMomentCandidate_sound
