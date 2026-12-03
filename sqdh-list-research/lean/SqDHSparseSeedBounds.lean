import Mathlib
open scoped BigOperators

/-!
Finite seed-level concentration for sparse factor bases. The hash moments and
tuple collision expectation remain explicit inputs; this file converts them
into a quantitative good-seed count and deterministic unique-target yield.
-/
namespace SqDH.SparseSeedBounds

theorem threshold_card_bound
    {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (s : Finset Ω) (t : ℝ)
    (nonnegative : ∀ ω, 0 ≤ f ω) (large : ∀ ω ∈ s, t ≤ f ω) :
    t * (s.card : ℝ) ≤ ∑ ω, f ω := by
  calc
    t * (s.card : ℝ) = ∑ _ω ∈ s, t := by simp [mul_comm]
    _ ≤ ∑ ω ∈ s, f ω := Finset.sum_le_sum large
    _ ≤ ∑ ω, f ω := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) (fun ω _ _ => nonnegative ω)

theorem size_bad_count
    {Ω : Type*} [Fintype Ω] (m : ℕ) (positive_m : 0 < m)
    (sizes : Ω → Fin m → ℝ) (L : ℝ) (positive_L : 0 < L)
    (large_L : 32 * (m : ℝ) ^ 3 ≤ L)
    (variance : (∑ ω, ∑ i, (sizes ω i - L) ^ 2) ≤
      (Fintype.card Ω : ℝ) * m * L) :
    8 * ((Finset.univ.filter fun ω =>
      ∃ i, L / (2 * (m : ℝ)) < |sizes ω i - L|).card : ℝ) ≤
        Fintype.card Ω := by
  classical
  let bad := Finset.univ.filter fun ω => ∃ i, L / (2 * (m : ℝ)) < |sizes ω i - L|
  let δ := L / (2 * (m : ℝ))
  have hm : (0 : ℝ) < m := by exact_mod_cast positive_m
  have hd : 0 ≤ δ := by dsimp [δ]; positivity
  have bound := threshold_card_bound (fun ω => ∑ i, (sizes ω i - L) ^ 2)
    bad (δ ^ 2) (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by
      intro ω hω
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hω).2
      have square : δ ^ 2 ≤ (sizes ω i - L) ^ 2 := by
        have h := (sq_le_sq₀ hd (abs_nonneg (sizes ω i - L))).mpr hi.le
        simpa only [sq_abs] using h
      exact square.trans (Finset.single_le_sum (fun j _ => sq_nonneg (sizes ω j - L))
        (Finset.mem_univ i)))
  have normalized : (L ^ 2 * (bad.card : ℝ)) / (2 * (m : ℝ)) ^ 2 ≤
      (Fintype.card Ω : ℝ) * m * L := by
    simpa only [δ, div_pow, div_mul_eq_mul_div] using bound.trans variance
  have cleared := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * (m : ℝ)) ^ 2)).mp normalized
  have reduced : L * (bad.card : ℝ) ≤ 4 * (Fintype.card Ω : ℝ) * (m : ℝ) ^ 3 := by
    apply (mul_le_mul_iff_right₀ positive_L).mp
    nlinarith [cleared]
  have larger := mul_le_mul_of_nonneg_right large_L (Nat.cast_nonneg bad.card : (0 : ℝ) ≤ bad.card)
  have last : (4 * (m : ℝ) ^ 3) * (8 * (bad.card : ℝ)) ≤
      (4 * (m : ℝ) ^ 3) * (Fintype.card Ω : ℝ) := by nlinarith [reduced, larger]
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 3)).mp last

theorem collision_bad_count
    {Ω : Type*} [Fintype Ω] (collisions : Ω → ℕ) (A : ℝ) (positive_A : 0 < A)
    (mean : (∑ ω, (collisions ω : ℝ)) ≤ (Fintype.card Ω : ℝ) * A / 32) :
    8 * ((Finset.univ.filter fun ω => A / 4 < (collisions ω : ℝ)).card : ℝ) ≤
      Fintype.card Ω := by
  classical
  let bad := Finset.univ.filter fun ω => A / 4 < (collisions ω : ℝ)
  have bound := threshold_card_bound (fun ω => (collisions ω : ℝ)) bad (A / 4)
    (fun ω => Nat.cast_nonneg _) (by
      intro ω hω
      exact ((Finset.mem_filter.mp hω).2).le)
  apply (mul_le_mul_iff_right₀ positive_A).mp
  change A * (8 * (bad.card : ℝ)) ≤ A * (Fintype.card Ω : ℝ)
  nlinarith [bound.trans mean]

theorem good_seed_count
    {Ω : Type*} [Fintype Ω] (m : ℕ) (positive_m : 0 < m)
    (sizes : Ω → Fin m → ℝ) (collisions : Ω → ℕ)
    (L : ℝ) (positive_L : 0 < L) (large_L : 32 * (m : ℝ) ^ 3 ≤ L)
    (variance : (∑ ω, ∑ i, (sizes ω i - L) ^ 2) ≤
      (Fintype.card Ω : ℝ) * m * L)
    (collision_mean : (∑ ω, (collisions ω : ℝ)) ≤
      (Fintype.card Ω : ℝ) * L ^ m / 32) :
    3 * (Fintype.card Ω : ℝ) ≤
      4 * ((Finset.univ.filter fun ω =>
        (∀ i, |sizes ω i - L| ≤ L / (2 * (m : ℝ))) ∧
        (collisions ω : ℝ) ≤ L ^ m / 4).card : ℝ) := by
  classical
  let good := Finset.univ.filter fun ω =>
    (∀ i, |sizes ω i - L| ≤ L / (2 * (m : ℝ))) ∧ (collisions ω : ℝ) ≤ L ^ m / 4
  let sizeBad := Finset.univ.filter fun ω => ∃ i, L / (2 * (m : ℝ)) < |sizes ω i - L|
  let collisionBad := Finset.univ.filter fun ω => L ^ m / 4 < (collisions ω : ℝ)
  have cover : (Finset.univ : Finset Ω) ⊆ good ∪ sizeBad ∪ collisionBad := by
    intro ω _
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      good, sizeBad, collisionBad]
    by_cases h : ∀ i, |sizes ω i - L| ≤ L / (2 * (m : ℝ))
    · by_cases c : (collisions ω : ℝ) ≤ L ^ m / 4
      · exact Or.inl (Or.inl ⟨h,c⟩)
      · exact Or.inr (lt_of_not_ge c)
    · push Not at h
      exact Or.inl (Or.inr h)
  have card_bound : Fintype.card Ω ≤ good.card + sizeBad.card + collisionBad.card := by
    calc
      Fintype.card Ω ≤ (good ∪ sizeBad ∪ collisionBad).card := by
        simpa using Finset.card_le_card cover
      _ ≤ (good ∪ sizeBad).card + collisionBad.card := Finset.card_union_le _ _
      _ ≤ good.card + sizeBad.card + collisionBad.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
  have real_bound : (Fintype.card Ω : ℝ) ≤ (good.card : ℝ) + sizeBad.card + collisionBad.card := by
    exact_mod_cast card_bound
  have hb := size_bad_count m positive_m sizes L positive_L large_L variance
  have hc := collision_bad_count collisions (L ^ m) (by positivity) collision_mean
  change 8 * (sizeBad.card : ℝ) ≤ Fintype.card Ω at hb
  change 8 * (collisionBad.card : ℝ) ≤ Fintype.card Ω at hc
  change 3 * (Fintype.card Ω : ℝ) ≤ 4 * (good.card : ℝ)
  linarith

theorem singleton_yield
    {R : Type*} [Fintype R] (Z : R → ℕ) (A : ℝ)
    (mass : A / 2 ≤ ∑ r, (Z r : ℝ))
    (collision_bound : (∑ r, ((Z r * (Z r - 1) : ℕ) : ℝ)) ≤ A / 4) :
    A / 4 ≤ ((Finset.univ.filter fun r => Z r = 1).card : ℝ) := by
  classical
  have pointwise (r : R) :
      Z r ≤ (if Z r = 1 then 1 else 0) + Z r * (Z r - 1) := by
    by_cases h0 : Z r = 0
    · simp [h0]
    by_cases h1 : Z r = 1
    · simp [h1]
    have h2 : 2 ≤ Z r := by omega
    simpa [h1] using Nat.mul_le_mul_left (Z r) (show 1 ≤ Z r - 1 by omega)
  have summed := Finset.sum_le_sum (s := Finset.univ) (fun r _ => pointwise r)
  have counted : (∑ r, Z r) ≤ (Finset.univ.filter fun r => Z r = 1).card +
      ∑ r, Z r * (Z r - 1) := by simpa [Finset.sum_add_distrib] using summed
  have real_counted : (∑ r, (Z r : ℝ)) ≤
      ((Finset.univ.filter fun r => Z r = 1).card : ℝ) +
      (∑ r, ((Z r * (Z r - 1) : ℕ) : ℝ)) := by exact_mod_cast counted
  linarith

/-- The size part of the good-seed event provides both the tuple mass and
the column budget. Bernoulli's inequality supplies the factor one half. -/
theorem balanced_sizes_product_and_sum
    (m : ℕ) (positive_m : 0 < m) (sizes : Fin m → ℝ)
    (L : ℝ) (positive_L : 0 < L)
    (balanced : ∀ i, |sizes i - L| ≤ L / (2 * (m : ℝ))) :
    L ^ m / 2 ≤ ∏ i, sizes i ∧ (∑ i, sizes i) ≤ 2 * (m : ℝ) * L := by
  have hm : (0 : ℝ) < m := by exact_mod_cast positive_m
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast positive_m
  have hinv : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mpr
    nlinarith
  have hbase : 0 ≤ (1 : ℝ) - 1 / (2 * (m : ℝ)) := by linarith
  have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
    have h := one_add_mul_le_pow (a := -((1 : ℝ) / (2 * (m : ℝ))))
      (by linarith) m
    have hleft : (1 : ℝ) + (m : ℝ) * (-(1 / (2 * (m : ℝ)))) = 1 / 2 := by
      field_simp
      ring
    simpa only [hleft, sub_eq_add_neg] using h
  have hprod : (L * (1 - 1 / (2 * (m : ℝ)))) ^ m ≤ ∏ i, sizes i := by
    calc
      _ = ∏ _i : Fin m, L * (1 - 1 / (2 * (m : ℝ))) := by simp
      _ ≤ ∏ i, sizes i := by
        apply Finset.prod_le_prod₀
        · intro _ _
          exact mul_nonneg positive_L.le hbase
        · intro i _
          have hi := (abs_le.mp (balanced i)).1
          have hform : L * (1 - 1 / (2 * (m : ℝ))) = L - L / (2 * (m : ℝ)) := by
            ring
          rw [hform]
          linarith
  have hsum : (∑ i, sizes i) ≤ (m : ℝ) * (L + L / (2 * (m : ℝ))) := by
    calc
      _ ≤ ∑ _i : Fin m, (L + L / (2 * (m : ℝ))) := by
        apply Finset.sum_le_sum
        intro i _
        have hi := (abs_le.mp (balanced i)).2
        linarith
      _ = _ := by simp [mul_add]
  constructor
  · rw [mul_pow] at hprod
    have hscaled := mul_le_mul_of_nonneg_left hbern (pow_nonneg positive_L.le m)
    nlinarith
  · have hform : (m : ℝ) * (L + L / (2 * (m : ℝ))) = ((m : ℝ) + 1 / 2) * L := by
      field_simp
    rw [hform] at hsum
    nlinarith

end SqDH.SparseSeedBounds

#print axioms SqDH.SparseSeedBounds.good_seed_count
#print axioms SqDH.SparseSeedBounds.singleton_yield
#print axioms SqDH.SparseSeedBounds.balanced_sizes_product_and_sum

