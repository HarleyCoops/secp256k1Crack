import Mathlib
open scoped BigOperators

/-!
Finite singleton isolation from first and factorial-second moments, and weighted
readout through a square-zero ring element. No hash-family counting theorem,
tensor-contraction algorithm, or running-time claim is assumed or proved here.
-/
namespace SqDH.IsolatedWitness

def singletonCount {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) : ℕ :=
  (Finset.univ.filter fun ω => Z ω = 1).card

theorem nat_factorial_second_cast (k : ℕ) :
    ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  cases k <;> simp [Nat.cast_add, Nat.cast_mul]

theorem singleton_pointwise (k : ℕ) :
    (k : ℝ) ≤ (if k = 1 then 1 else 0) + (k : ℝ) * ((k : ℝ) - 1) := by
  by_cases h0 : k = 0
  · simp [h0]
  by_cases h1 : k = 1
  · simp [h1]
  have hk : (2 : ℝ) ≤ k := by
    exact_mod_cast (show 2 ≤ k by omega)
  simp only [ite_eq_right h1]
  nlinarith

theorem singleton_sum_lower_bound
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) :
    (∑ ω : Ω, (Z ω : ℝ)) -
      (∑ ω : Ω, (Z ω : ℝ) * ((Z ω : ℝ) - 1)) ≤
      (singletonCount Z : ℝ) := by
  classical
  have hc : (∑ ω : Ω, if Z ω = 1 then (1 : ℝ) else 0) =
      (singletonCount Z : ℝ) := by
    simp [singletonCount]
  have h := Finset.sum_le_sum
    (s := Finset.univ) (fun ω _ => singleton_pointwise (Z ω))
  rw [Finset.sum_add_distrib, hc] at h
  linarith

theorem singleton_moment_lower_bound
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) (μ : ℝ)
    (first : (∑ ω : Ω, (Z ω : ℝ)) = (Fintype.card Ω : ℝ) * μ)
    (second : (∑ ω : Ω, (Z ω : ℝ) * ((Z ω : ℝ) - 1)) ≤
      (Fintype.card Ω : ℝ) * μ ^ 2) :
    (Fintype.card Ω : ℝ) * (μ - μ ^ 2) ≤ (singletonCount Z : ℝ) := by
  have h := singleton_sum_lower_bound Z
  rw [first] at h
  nlinarith

theorem isolation_interval_bound (μ : ℝ)
    (lo : 1 / 4 ≤ μ) (hi : μ ≤ 1 / 2) :
    (3 / 16 : ℝ) ≤ μ - μ ^ 2 := by
  have h : 0 ≤ (μ - 1 / 4) * (3 / 4 - μ) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem singleton_count_three_sixteenths
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) (μ : ℝ)
    (first : (∑ ω : Ω, (Z ω : ℝ)) = (Fintype.card Ω : ℝ) * μ)
    (second : (∑ ω : Ω, (Z ω : ℝ) * ((Z ω : ℝ) - 1)) ≤
      (Fintype.card Ω : ℝ) * μ ^ 2)
    (lo : 1 / 4 ≤ μ) (hi : μ ≤ 1 / 2) :
    (3 / 16 : ℝ) * Fintype.card Ω ≤ (singletonCount Z : ℝ) := by
  have hμ := isolation_interval_bound μ lo hi
  have hc : (0 : ℝ) ≤ Fintype.card Ω := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hμ hc
  have h := singleton_moment_lower_bound Z μ first second
  nlinarith

theorem singleton_probability_three_sixteenths
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (Z : Ω → ℕ) (μ : ℝ)
    (first : (∑ ω : Ω, (Z ω : ℝ)) = (Fintype.card Ω : ℝ) * μ)
    (second : (∑ ω : Ω, (Z ω : ℝ) * ((Z ω : ℝ) - 1)) ≤
      (Fintype.card Ω : ℝ) * μ ^ 2)
    (lo : 1 / 4 ≤ μ) (hi : μ ≤ 1 / 2) :
    (3 / 16 : ℝ) ≤ (singletonCount Z : ℝ) / Fintype.card Ω := by
  apply (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0 : ℝ) <
    Fintype.card Ω)).2
  exact singleton_count_three_sixteenths Z μ first second lo hi

theorem square_zero_weighted_product
    {R I : Type*} [CommRing R] (s : Finset I) (c : I → R)
    (ε : R) (nilpotent : ε ^ 2 = 0) :
    (∏ i ∈ s, (1 + c i * ε)) = 1 + (∑ i ∈ s, c i) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    calc
      (1 + c a * ε) * (1 + (∑ i ∈ s, c i) * ε) =
          1 + (c a + ∑ i ∈ s, c i) * ε +
            (c a * ∑ i ∈ s, c i) * ε ^ 2 := by ring
      _ = 1 + (c a + ∑ i ∈ s, c i) * ε := by rw [nilpotent]; ring

theorem square_zero_weighted_sum
    {R I W : Type*} [CommRing R]
    (witnesses : Finset W) (bits : Finset I) (c : W → I → R)
    (ε : R) (nilpotent : ε ^ 2 = 0) :
    (∑ w ∈ witnesses, ∏ i ∈ bits, (1 + c w i * ε)) =
      (witnesses.card : R) + (∑ w ∈ witnesses, ∑ i ∈ bits, c w i) * ε := by
  classical
  simp_rw [square_zero_weighted_product bits _ ε nilpotent]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  simp

/-- This specializes to dual numbers over any modular coefficient ring. -/
theorem dual_number_weighted_product
    {R I : Type*} [CommRing R] (s : Finset I) (c : I → R) :
    (∏ i ∈ s, (1 + (algebraMap R (DualNumber R) (c i)) * DualNumber.eps)) =
      1 + (algebraMap R (DualNumber R) (∑ i ∈ s, c i)) * DualNumber.eps := by
  simpa only [map_sum] using
    square_zero_weighted_product s
      (fun i => algebraMap R (DualNumber R) (c i)) DualNumber.eps
      (DualNumber.eps_pow_two (R := R))

/-- The arithmetic range needed when the hash threshold is floor(H/(2M)). -/
theorem threshold_mean_bounds (M H : ℕ) (positive : 0 < M) (large : 4 * M ≤ H) :
    (1 / 4 : ℝ) ≤ ((M * (H / (2 * M)) : ℕ) : ℝ) / H ∧
      ((M * (H / (2 * M)) : ℕ) : ℝ) / H ≤ (1 / 2 : ℝ) := by
  have hp : 0 < 2 * M := by omega
  have hdiv := Nat.div_add_mod H (2 * M)
  have hrem := Nat.mod_lt H hp
  have hlo : H ≤ 4 * M * (H / (2 * M)) := by nlinarith
  have hhi : 2 * M * (H / (2 * M)) ≤ H := by omega
  have hH : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlo' : (H : ℝ) ≤ 4 * (M : ℝ) * (H / (2 * M) : ℕ) := by exact_mod_cast hlo
  have hhi' : 2 * (M : ℝ) * (H / (2 * M) : ℕ) ≤ (H : ℝ) := by exact_mod_cast hhi
  push_cast
  constructor
  · apply (le_div_iff₀ hH).2
    nlinarith
  · apply (div_le_iff₀ hH).2
    nlinarith

theorem dual_number_weighted_sum
    {R I W : Type*} [CommRing R]
    (witnesses : Finset W) (bits : Finset I) (c : W → I → R) :
    (∑ w ∈ witnesses, ∏ i ∈ bits,
      (1 + algebraMap R (DualNumber R) (c w i) * DualNumber.eps)) =
      algebraMap R (DualNumber R) (witnesses.card : R) +
        algebraMap R (DualNumber R) (∑ w ∈ witnesses, ∑ i ∈ bits, c w i) *
          DualNumber.eps := by
  simpa only [map_sum, map_natCast] using
    square_zero_weighted_sum witnesses bits
      (fun w i => algebraMap R (DualNumber R) (c w i)) DualNumber.eps
      (DualNumber.eps_pow_two (R := R))

theorem dual_number_weighted_sum_coordinates
    {R I W : Type*} [CommRing R]
    (witnesses : Finset W) (bits : Finset I) (c : W → I → R) :
    let encoded : DualNumber R := ∑ w ∈ witnesses, ∏ i ∈ bits,
      (1 + algebraMap R (DualNumber R) (c w i) * DualNumber.eps)
    encoded.fst = (witnesses.card : R) ∧
      encoded.snd = ∑ w ∈ witnesses, ∑ i ∈ bits, c w i := by
  dsimp only
  rw [dual_number_weighted_sum]
  constructor <;> simp [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum,
    TrivSqZeroExt.algebraMap_eq_inl]

end SqDH.IsolatedWitness
