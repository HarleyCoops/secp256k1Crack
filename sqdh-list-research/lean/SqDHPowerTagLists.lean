import Mathlib

/-!
A finite specification of point lists obtained from a coordinate power tag.
The cardinality and inclusion theorems do not provide an efficient predictor,
field-root enumerator, or inverse to the abscissa map. The direct Finset
definition enumerates the supplied finite point domain.
-/

open scoped BigOperators

namespace SqDH.PowerTagLists

variable {F E : Type*} [Field F] [DecidableEq F] [Fintype E] [DecidableEq E]

def powerTagList (O : E) (x : E → F) (B : ℕ) (c : F) : Finset E :=
  insert O (Finset.univ.filter (fun Q => Q ≠ O ∧ x Q ^ B = c))

def nonidentityFibre (O : E) (x : E → F) (a : F) : Finset E :=
  Finset.univ.filter (fun Q => Q ≠ O ∧ x Q = a)

theorem mem_powerTagList_iff
    (O : E) (x : E → F) (B : ℕ) (c : F) (Q : E) :
    Q ∈ powerTagList O x B c ↔ Q = O ∨ x Q ^ B = c := by
  by_cases h : Q = O <;> simp [powerTagList, h]

theorem identity_mem_powerTagList
    (O : E) (x : E → F) (B : ℕ) (c : F) :
    O ∈ powerTagList O x B c := by
  simp [powerTagList]

theorem correct_tag_inclusion
    (O : E) (x : E → F) (B : ℕ) (c : F)
    (Q : E) (correct : x Q ^ B = c) :
    Q ∈ powerTagList O x B c :=
  (mem_powerTagList_iff O x B c Q).mpr (Or.inr correct)

/-- Distinct roots suffice; repeated or inseparable roots cause no issue. -/
theorem powerTagList_card_le
    (O : E) (x : E → F) (B : ℕ) (positive : 0 < B) (c : F)
    (fibres : ∀ a : F, (nonidentityFibre O x a).card ≤ 2) :
    (powerTagList O x B c).card ≤ 2*B + 1 := by
  classical
  let roots : Finset F := (Polynomial.nthRoots B c).toFinset
  let candidates : Finset E :=
    Finset.univ.filter (fun Q => Q ≠ O ∧ x Q ^ B = c)
  have hroots : roots.card ≤ B :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots B c)
  have hsub : candidates ⊆ roots.biUnion (nonidentityFibre O x) := by
    intro Q hQ
    have h := Finset.mem_filter.mp hQ
    apply Finset.mem_biUnion.mpr
    refine ⟨x Q, ?_, ?_⟩
    · exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_nthRoots positive).mpr h.2.2)
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h.2.1, rfl⟩
  have hc : candidates.card ≤ 2*B := by
    calc
      candidates.card ≤ (roots.biUnion (nonidentityFibre O x)).card :=
        Finset.card_le_card hsub
      _ ≤ ∑ a ∈ roots, (nonidentityFibre O x a).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ roots, 2 :=
        Finset.sum_le_sum fun a _ => fibres a
      _ = 2*roots.card := by simp [Nat.mul_comm]
      _ ≤ 2*B := Nat.mul_le_mul_left 2 hroots
  exact (Finset.card_insert_le O candidates).trans
    (Nat.add_le_add_right hc 1)

end SqDH.PowerTagLists

namespace SqDH.SingletonContraction

theorem weighted_singleton_contraction
    {I R : Type*} [DecidableEq I] [CommSemiring R]
    (grid : Finset I) (Q : I) (w f : I → R) (inside : Q ∈ grid)
    (vanishes : ∀ i ∈ grid, i ≠ Q → w i = 0) :
    (∑ i ∈ grid, w i * f i) = (∑ i ∈ grid, w i) * f Q := by
  have hw : (∑ i ∈ grid, w i) = w Q := by
    apply Finset.sum_eq_single Q
    · intro i hi hne
      exact vanishes i hi hne
    · intro h
      exact (h inside).elim
  have hwf : (∑ i ∈ grid, w i * f i) = w Q * f Q := by
    apply Finset.sum_eq_single Q
    · intro i hi hne
      rw [vanishes i hi hne, zero_mul]
    · intro h
      exact (h inside).elim
  rw [hw, hwf]

theorem weighted_singleton_ratio
    {I F : Type*} [DecidableEq I] [Field F]
    (grid : Finset I) (Q : I) (w f : I → F) (inside : Q ∈ grid)
    (vanishes : ∀ i ∈ grid, i ≠ Q → w i = 0)
    (nonzero : (∑ i ∈ grid, w i) ≠ 0) :
    (∑ i ∈ grid, w i * f i) / (∑ i ∈ grid, w i) = f Q := by
  apply (div_eq_iff nonzero).mpr
  rw [weighted_singleton_contraction grid Q w f inside vanishes]
  exact mul_comm _ _

end SqDH.SingletonContraction

#print axioms SqDH.PowerTagLists.powerTagList_card_le
#print axioms SqDH.SingletonContraction.weighted_singleton_ratio

namespace SqDH.PowerTagLists

variable {F E : Type*} [Field F] [DecidableEq F] [Fintype E] [DecidableEq E]

/-- Injective powering leaves one abscissa, irrespective of exponent size. -/
theorem powerTagList_card_le_of_injective_power
    (O : E) (x : E → F) (B : ℕ) (c : F)
    (injective : Function.Injective (fun a : F => a^B))
    (fibres : ∀ a : F, (nonidentityFibre O x a).card ≤ 2) :
    (powerTagList O x B c).card ≤ 3 := by
  let candidates : Finset E :=
    Finset.univ.filter (fun Q => Q ≠ O ∧ x Q ^ B = c)
  have hc : candidates.card ≤ 2 := by
    by_cases h : candidates.Nonempty
    · obtain ⟨P,hP⟩ := h
      have hp := Finset.mem_filter.mp hP
      have hsub : candidates ⊆ nonidentityFibre O x (x P) := by
        intro Q hQ
        have hq := Finset.mem_filter.mp hQ
        have same : x Q = x P :=
          injective (hq.2.2.trans hp.2.2.symm)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hq.2.1, same⟩
      exact (Finset.card_le_card hsub).trans (fibres (x P))
    · have he : candidates = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp h
      rw [he]
      simp
  exact (Finset.card_insert_le O candidates).trans
    (Nat.add_le_add_right hc 1)

theorem injective_power_of_coprime_units_card [Finite F]
    (B : ℕ) (positive : 0 < B)
    (coprime : Nat.Coprime (Nat.card Fˣ) B) :
    Function.Injective (fun a : F => a^B) := by
  intro a b h
  by_cases ha : a = 0
  · subst a
    have hb : b^B = 0 := by
      simpa [zero_pow positive.ne'] using h.symm
    exact ((pow_eq_zero_iff positive.ne').mp hb).symm
  · have hb : b ≠ 0 := by
      intro hb
      subst b
      have hz : a^B = 0 := by
        simpa [zero_pow positive.ne'] using h
      exact (pow_ne_zero B ha) hz
    have hu : (Units.mk0 a ha)^B = (Units.mk0 b hb)^B := by
      apply Units.ext
      simpa using h
    have he := (coprime.pow_left_bijective (G := Fˣ)).injective hu
    exact congrArg Units.val he

theorem powerTagList_card_le_of_coprime [Finite F]
    (O : E) (x : E → F) (B : ℕ) (positive : 0 < B) (c : F)
    (coprime : Nat.Coprime (Nat.card Fˣ) B)
    (fibres : ∀ a : F, (nonidentityFibre O x a).card ≤ 2) :
    (powerTagList O x B c).card ≤ 3 :=
  powerTagList_card_le_of_injective_power O x B c
    (injective_power_of_coprime_units_card B positive coprime) fibres

/-- A positive inverse exponent also handles the zero field element. -/
theorem power_inverse_exponent [Finite F]
    (B d : ℕ) (positiveB : 0 < B) (positiveD : 0 < d)
    (inverseExponent : Nat.ModEq (Nat.card Fˣ) (B*d) 1) (a : F) :
    (a^B)^d = a := by
  by_cases ha : a = 0
  · simp [ha, zero_pow positiveB.ne', zero_pow positiveD.ne']
  · let u : Fˣ := Units.mk0 a ha
    have hu : (u^B)^d = u := by
      rw [← pow_mul, ← pow_mod_natCard u (B*d), inverseExponent,
        pow_mod_natCard, pow_one]
    exact congrArg Units.val hu

theorem recover_from_power_tag [Finite F]
    (B d : ℕ) (positiveB : 0 < B) (positiveD : 0 < d)
    (inverseExponent : Nat.ModEq (Nat.card Fˣ) (B*d) 1)
    (a c : F) (correct : a^B = c) :
    c^d = a := by
  rw [← correct]
  exact power_inverse_exponent B d positiveB positiveD inverseExponent a

end SqDH.PowerTagLists

#print axioms SqDH.PowerTagLists.powerTagList_card_le_of_coprime
#print axioms SqDH.PowerTagLists.recover_from_power_tag
