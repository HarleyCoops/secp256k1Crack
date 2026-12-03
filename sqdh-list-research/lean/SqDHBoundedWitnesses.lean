import Mathlib
open scoped BigOperators

/-!
Bounded witness fibers: truncating large fibers preserves coverage when the
first moment is bounded. Local binomial weights encode a word without adding
network wires. Polynomial identities and coefficient lifting are checked here;
network construction, Newton reconstruction and its runtime are not.
-/
namespace SqDH.BoundedWitnesses

theorem bounded_fiber_count
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ) (K : ℕ) :
    (K + 1) * (Finset.univ.filter fun ω => 0 < Z ω).card ≤
      (K + 1) * (Finset.univ.filter fun ω => 0 < Z ω ∧ Z ω ≤ K).card +
        ∑ ω, Z ω := by
  classical
  have pointwise (ω : Ω) :
      (if 0 < Z ω then (K + 1) else 0) ≤
        (if 0 < Z ω ∧ Z ω ≤ K then (K + 1) else 0) + Z ω := by
    split_ifs <;> omega
  have summed := Finset.sum_le_sum
    (s := Finset.univ) (fun ω _ => pointwise ω)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
    Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm, zero_mul, Nat.cast_id, add_mul, one_mul] using summed

theorem bounded_twenty_coverage
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ)
    (coverage : 2 * Fintype.card Ω ≤
      5 * (Finset.univ.filter fun ω => 0 < Z ω).card)
    (first_moment : (∑ ω, Z ω) ≤ 2 * Fintype.card Ω) :
    3 * Fintype.card Ω ≤
      10 * (Finset.univ.filter fun ω => 0 < Z ω ∧ Z ω ≤ 20).card := by
  have bound := bounded_fiber_count Z 20
  omega

theorem local_weight_product
    {R I : Type*} [CommMonoid R] (s : Finset I) (x : R) (bits : I → ℕ) :
    (∏ i ∈ s, x ^ bits i) = x ^ (∑ i ∈ s, bits i) := by
  rw [Finset.prod_pow_eq_pow_sum]

theorem binomial_weight_coeff
    {R I W : Type*} [CommSemiring R]
    (witnesses : Finset W) (positions : Finset I)
    (bits : W → I → ℕ) (k : ℕ) :
    (∑ w ∈ witnesses, ∏ i ∈ positions,
      (1 + Polynomial.X : Polynomial R) ^ bits w i).coeff k =
    ∑ w ∈ witnesses, ((∑ i ∈ positions, bits w i).choose k : R) := by
  simp_rw [local_weight_product, Polynomial.finsetSum_coeff,
    Polynomial.coeff_one_add_X_pow]

/-- A safe bound also on rejected high-multiplicity inputs. -/
theorem binomial_sum_bound
    {W : Type*} (witnesses : Finset W) (word : W → ℕ) (Q K k : ℕ)
    (q_positive : 1 ≤ Q) (count_bound : witnesses.card ≤ Q)
    (word_bound : ∀ w ∈ witnesses, word w ≤ Q) (degree_bound : k ≤ K) :
    (∑ w ∈ witnesses, (word w).choose k) ≤ Q ^ (K + 1) := by
  calc
    (∑ w ∈ witnesses, (word w).choose k) ≤ ∑ w ∈ witnesses, Q ^ K := by
      apply Finset.sum_le_sum
      intro w hw
      exact (Nat.choose_le_pow (word w) k).trans
        ((Nat.pow_le_pow_left (word_bound w hw) k).trans
          (Nat.pow_le_pow_right q_positive degree_bound))
    _ = witnesses.card * Q ^ K := by simp
    _ ≤ Q * Q ^ K := Nat.mul_le_mul_right _ count_bound
    _ = Q ^ (K + 1) := by rw [pow_succ, mul_comm]

theorem binomial_sum_lt_modulus
    {W : Type*} (witnesses : Finset W) (word : W → ℕ) (B K k : ℕ)
    (count_bound : witnesses.card ≤ 2 ^ B)
    (word_bound : ∀ w ∈ witnesses, word w ≤ 2 ^ B)
    (degree_bound : k ≤ K) :
    (∑ w ∈ witnesses, (word w).choose k) < 2 ^ ((K + 1) * B + 1) := by
  have bound := binomial_sum_bound witnesses word (2 ^ B) K k
    (Nat.one_le_pow B 2 (by decide)) count_bound word_bound degree_bound
  have rewrite_power : (2 ^ B) ^ (K + 1) = 2 ^ ((K + 1) * B) := by
    rw [← pow_mul, Nat.mul_comm B (K + 1)]
  rw [rewrite_power] at bound
  have positive : 0 < 2 ^ ((K + 1) * B) := by positivity
  rw [pow_succ]
  omega

theorem binomial_sum_exact_lift
    {W : Type*} (witnesses : Finset W) (word : W → ℕ) (B K k : ℕ)
    (count_bound : witnesses.card ≤ 2 ^ B)
    (word_bound : ∀ w ∈ witnesses, word w ≤ 2 ^ B)
    (degree_bound : k ≤ K) :
    (∑ w ∈ witnesses, ((word w).choose k :
      ZMod (2 ^ ((K + 1) * B + 1)))).val =
        ∑ w ∈ witnesses, (word w).choose k := by
  rw [← Nat.cast_sum]
  exact ZMod.val_natCast_of_lt
    (binomial_sum_lt_modulus witnesses word B K k count_bound word_bound degree_bound)

theorem zeroth_binomial_sum
    {W : Type*} (witnesses : Finset W) (word : W → ℕ) :
    (∑ w ∈ witnesses, (word w).choose 0) = witnesses.card := by
  simp


theorem bounded_two_coverage
    {Ω : Type*} [Fintype Ω] (Z : Ω → ℕ)
    (coverage : 2 * Fintype.card Ω ≤
      5 * (Finset.univ.filter fun ω => 0 < Z ω).card)
    (first_moment : 9 * (∑ ω, Z ω) ≤ 10 * Fintype.card Ω) :
    4 * Fintype.card Ω ≤
      135 * (Finset.univ.filter fun ω => 0 < Z ω ∧ Z ω ≤ 2).card := by
  have bound := bounded_fiber_count Z 2
  omega

theorem choose_low_degree_lt_square (w Q k : ℕ)
    (large : 1 < Q) (word_bound : w < Q) (degree_bound : k ≤ 2) :
    w.choose k < Q ^ 2 := by
  interval_cases k
  · simp only [Nat.choose_zero_right]
    nlinarith
  · simp only [Nat.choose_one_right]
    nlinarith
  · have bound := Nat.choose_le_pow w 2
    nlinarith

theorem two_binomial_sum_lt
    {W : Type*} (witnesses : Finset W) (word : W → ℕ) (Q k : ℕ)
    (large : 1 < Q) (count_bound : witnesses.card ≤ 2)
    (word_bound : ∀ w ∈ witnesses, word w < Q) (degree_bound : k ≤ 2) :
    (∑ w ∈ witnesses, (word w).choose k) < 2 * Q ^ 2 := by
  have pointwise (w : W) (hw : w ∈ witnesses) :
      (word w).choose k ≤ Q ^ 2 - 1 := by
    have := choose_low_degree_lt_square (word w) Q k large (word_bound w hw) degree_bound
    omega
  have bound := Finset.sum_le_sum pointwise
  have simplified : (∑ w ∈ witnesses, (word w).choose k) ≤
      witnesses.card * (Q ^ 2 - 1) := by simpa using bound
  have := Nat.mul_le_mul_right (Q ^ 2 - 1) count_bound
  have : 0 < Q ^ 2 := by positivity
  omega

theorem two_binomial_sum_exact_lift
    {W : Type*} (witnesses : Finset W) (word : W → ℕ) (B k : ℕ)
    (bits_positive : 0 < B) (count_bound : witnesses.card ≤ 2)
    (word_bound : ∀ w ∈ witnesses, word w < 2 ^ B) (degree_bound : k ≤ 2) :
    (∑ w ∈ witnesses, ((word w).choose k : ZMod (2 ^ (2 * B + 1)))).val =
        ∑ w ∈ witnesses, (word w).choose k := by
  rw [← Nat.cast_sum]
  apply ZMod.val_natCast_of_lt
  have large : 1 < 2 ^ B := by exact Nat.one_lt_pow (Nat.ne_of_gt bits_positive) (by decide)
  have bound := two_binomial_sum_lt witnesses word (2 ^ B) k
    large count_bound word_bound degree_bound
  convert bound using 1
  rw [pow_succ, ← pow_mul, Nat.mul_comm B 2, Nat.mul_comm]

theorem twice_choose_two_int (w : ℕ) :
    2 * (w.choose 2 : ℤ) = (w : ℤ) * ((w : ℤ) - 1) := by
  have rational : 2 * (w.choose 2 : ℚ) = (w : ℚ) * ((w : ℚ) - 1) := by
    rw [Nat.cast_choose_two]
    ring
  exact_mod_cast rational

def decodePair (c1 c2 : ℤ) : ℤ × ℤ :=
  let difference := Int.sqrt (4 * c2 + 2 * c1 - c1 ^ 2)
  ((c1 - difference) / 2, (c1 + difference) / 2)

theorem two_word_discriminant (x y : ℕ) :
    4 * ((x.choose 2 : ℤ) + (y.choose 2 : ℤ)) +
      2 * ((x : ℤ) + y) - ((x : ℤ) + y) ^ 2 = ((y : ℤ) - x) ^ 2 := by
  have hx := twice_choose_two_int x
  have hy := twice_choose_two_int y
  nlinarith

theorem decodePair_correct (x y : ℕ) (ordered : x ≤ y) :
    decodePair ((x : ℤ) + y) ((x.choose 2 : ℤ) + (y.choose 2 : ℤ)) =
      ((x : ℤ), (y : ℤ)) := by
  unfold decodePair
  rw [two_word_discriminant, pow_two, Int.sqrt_eq]
  have nonneg : 0 ≤ (y : ℤ) - x := by exact Int.sub_nonneg.mpr (by exact_mod_cast ordered)
  rw [Int.natAbs_of_nonneg nonneg]
  apply Prod.ext
  · apply Int.ediv_eq_of_eq_mul_left (by norm_num)
    ring
  · apply Int.ediv_eq_of_eq_mul_left (by norm_num)
    ring


def decodeBoundedTwo (c0 c1 c2 : ℕ) : List ℕ :=
  if c0 = 1 then [c1]
  else if c0 = 2 then
    let pair := decodePair (c1 : ℤ) (c2 : ℤ)
    [pair.1.toNat, pair.2.toNat]
  else []

theorem decodeBoundedTwo_pair (x y : ℕ) (ordered : x ≤ y) :
    decodeBoundedTwo 2 (x + y) (x.choose 2 + y.choose 2) = [x,y] := by
  simp only [decodeBoundedTwo, show ¬ (2 : ℕ) = 1 by decide, ↓reduceIte,
    Nat.cast_add, decodePair_correct x y ordered, Int.toNat_natCast]

theorem decodeBoundedTwo_correct (witnesses : Finset ℕ)
    (small : witnesses.card ≤ 2) :
    (decodeBoundedTwo witnesses.card (∑ w ∈ witnesses, w)
      (∑ w ∈ witnesses, w.choose 2)).toFinset = witnesses := by
  by_cases zero : witnesses.card = 0
  · have empty := Finset.card_eq_zero.mp zero
    simp [empty, decodeBoundedTwo]
  by_cases one : witnesses.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp one
    simp [decodeBoundedTwo]
  have two : witnesses.card = 2 := by omega
  obtain ⟨x,y,different,rfl⟩ := Finset.card_eq_two.mp two
  have sums : (∑ w ∈ ({x,y} : Finset ℕ), w) = x+y ∧
      (∑ w ∈ ({x,y} : Finset ℕ), w.choose 2) = x.choose 2+y.choose 2 := by
    simp [different]
  rw [two, sums.1, sums.2]
  rcases le_total x y with ordered | ordered
  · rw [decodeBoundedTwo_pair x y ordered]
    simp
  · rw [Nat.add_comm x y, Nat.add_comm (x.choose 2) (y.choose 2),
      decodeBoundedTwo_pair y x ordered]
    simp [Finset.pair_comm]


def decodeResidues (B : ℕ)
    (coeff : Fin 3 → ZMod (2 ^ (2 * B + 1))) : List ℕ :=
  decodeBoundedTwo (coeff 0).val (coeff 1).val (coeff 2).val

theorem decodeResidues_correct
    (witnesses : Finset ℕ) (B : ℕ) (bits_positive : 0 < B)
    (word_bound : ∀ w ∈ witnesses, w < 2 ^ B) :
    (decodeResidues B (fun k =>
      ∑ w ∈ witnesses, (w.choose (k : ℕ) : ZMod (2 ^ (2 * B + 1))))).toFinset =
      if witnesses.card ≤ 2 then witnesses else ∅ := by
  have count_bound : witnesses.card ≤ 2 ^ B := by
    have subset : witnesses ⊆ Finset.range (2 ^ B) := by
      intro w hw
      exact Finset.mem_range.mpr (word_bound w hw)
    simpa using Finset.card_le_card subset
  have count_lt : witnesses.card < 2 ^ (2 * B + 1) :=
    count_bound.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have count_lift :
      (∑ w ∈ witnesses, (w.choose 0 : ZMod (2 ^ (2 * B + 1)))).val =
        witnesses.card := by
    simp only [Nat.choose_zero_right, Nat.cast_one, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    exact ZMod.val_natCast_of_lt count_lt
  unfold decodeResidues
  change (decodeBoundedTwo
    (∑ w ∈ witnesses, (w.choose 0 : ZMod (2 ^ (2 * B + 1)))).val
    (∑ w ∈ witnesses, (w.choose 1 : ZMod (2 ^ (2 * B + 1)))).val
    (∑ w ∈ witnesses, (w.choose 2 : ZMod (2 ^ (2 * B + 1)))).val).toFinset = _
  rw [count_lift]
  by_cases small : witnesses.card ≤ 2
  · have lift_one := two_binomial_sum_exact_lift witnesses id B 1
      bits_positive small word_bound (by decide)
    have lift_two := two_binomial_sum_exact_lift witnesses id B 2
      bits_positive small word_bound (by decide)
    simp only [id_eq] at lift_one lift_two
    rw [ite_eq_left small, lift_one, lift_two]
    simpa only [Nat.choose_one_right] using decodeBoundedTwo_correct witnesses small
  · rw [ite_eq_right small]
    have not_one : witnesses.card ≠ 1 := by omega
    have not_two : witnesses.card ≠ 2 := by omega
    simp [decodeBoundedTwo, not_one, not_two]

end SqDH.BoundedWitnesses

#print axioms SqDH.BoundedWitnesses.bounded_twenty_coverage
#print axioms SqDH.BoundedWitnesses.binomial_weight_coeff
#print axioms SqDH.BoundedWitnesses.binomial_sum_exact_lift

#print axioms SqDH.BoundedWitnesses.bounded_two_coverage
#print axioms SqDH.BoundedWitnesses.two_binomial_sum_exact_lift
#print axioms SqDH.BoundedWitnesses.decodePair_correct

#print axioms SqDH.BoundedWitnesses.decodeBoundedTwo_correct

#print axioms SqDH.BoundedWitnesses.decodeResidues_correct
