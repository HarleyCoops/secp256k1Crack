import Mathlib

open scoped BigOperators

/-!
The combinatorial input to the sparse-factor-base second-moment bound.
For two tuples with a fixed sum, agreement outside a nonempty slot set D
leaves at most |G|^(|I| + |D| - 2) possibilities. We prove this by an explicit
restriction map and injectivity: one pivot coordinate in each tuple is
determined by its sum. Exactly one differing slot is impossible.

The statements hold for every finite additive commutative group. They do not
assume primality, random factor bases, a contraction algorithm, or a runtime
bound. The probability and algorithmic composition are outside this file.
-/

namespace SqDH.SparseTuplePairs

variable {I G : Type*} [Fintype I] [AddCommGroup G]

/-- Equal sums determine the remaining coordinate once all others agree. -/
theorem eq_of_sum_eq_and_eq_off (p : I) {A B : I → G}
    (hs : (∑ i, A i) = ∑ i, B i)
    (hoff : ∀ i, i ≠ p → A i = B i) : A = B := by
  classical
  have he : (∑ i ∈ Finset.univ.erase p, A i) =
      ∑ i ∈ Finset.univ.erase p, B i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hoff i (Finset.mem_erase.mp hi).1
  have hp : A p = B p := by
    apply add_right_cancel (b := ∑ i ∈ Finset.univ.erase p, B i)
    calc
      A p + (∑ i ∈ Finset.univ.erase p, B i) =
          A p + (∑ i ∈ Finset.univ.erase p, A i) := by rw [he]
      _ = ∑ i, A i := Finset.add_sum_erase _ _ (Finset.mem_univ p)
      _ = ∑ i, B i := hs
      _ = B p + (∑ i ∈ Finset.univ.erase p, B i) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ p)).symm
  funext i
  by_cases hi : i = p
  · simpa [hi] using hp
  · exact hoff i hi

/-- Ordered pairs with both sums R and agreement at every slot outside D.
Coincidences inside D are allowed. -/
abbrev AgreeingPairs (D : Finset I) (R : G) :=
  {AB : (I → G) × (I → G) //
    (∑ i, AB.1 i) = R ∧ (∑ i, AB.2 i) = R ∧
      ∀ i, i ∉ D → AB.1 i = AB.2 i}

section Finite

variable [DecidableEq I] [Fintype G]

/-- Keep all coordinates of the first tuple except the pivot, and only the
nonpivot coordinates in D of the second tuple. -/
def freeCoordinates (D : Finset I) (R : G) (p : I) :
    AgreeingPairs D R →
      (↑(Finset.univ.erase p : Finset I) → G) × (↑(D.erase p) → G) :=
  fun AB => (fun i => AB.val.1 i, fun i => AB.val.2 i)

omit [Fintype G] in
theorem freeCoordinates_injective (D : Finset I) (R : G) (p : I) :
    Function.Injective (freeCoordinates D R p) := by
  intro AB CD h
  have ha : AB.val.1 = CD.val.1 := by
    apply eq_of_sum_eq_and_eq_off p (AB.property.1.trans CD.property.1.symm)
    intro i hi
    exact congrFun (congrArg Prod.fst h) ⟨i, by simp [hi]⟩
  have hb : AB.val.2 = CD.val.2 := by
    apply eq_of_sum_eq_and_eq_off p
      (AB.property.2.1.trans CD.property.2.1.symm)
    intro i hi
    by_cases hiD : i ∈ D
    · exact congrFun (congrArg Prod.snd h) ⟨i, Finset.mem_erase.mpr ⟨hi, hiD⟩⟩
    · calc
        AB.val.2 i = AB.val.1 i := (AB.property.2.2 i hiD).symm
        _ = CD.val.1 i := congrFun ha i
        _ = CD.val.2 i := CD.property.2.2 i hiD
  exact Subtype.ext (Prod.ext ha hb)

/-- The two sums remove two free coordinates. This is proved by counting the
codomain of the explicit injection above, rather than assuming a pair bound. -/
theorem agreeingPairs_card_le (D : Finset I) (R : G) (p : I) (hp : p ∈ D) :
    Nat.card (AgreeingPairs D R) ≤
      Fintype.card G ^ (Fintype.card I + D.card - 2) := by
  classical
  let : Fintype (AgreeingPairs D R) := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective
    (freeCoordinates D R p) (freeCoordinates_injective D R p)
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨p⟩
  have hd : 1 ≤ D.card := Finset.card_pos.mpr ⟨p, hp⟩
  have hexp : Fintype.card I - 1 + (D.card - 1) =
      Fintype.card I + D.card - 2 := by omega
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ p),
    Finset.card_univ, Finset.card_erase_of_mem hp, ← pow_add, hexp] using h

/-- A nonempty set of potentially differing slots suffices for the bound. -/
theorem agreeingPairs_card_le_of_nonempty (D : Finset I) (R : G)
    (hD : D.Nonempty) :
    Nat.card (AgreeingPairs D R) ≤
      Fintype.card G ^ (Fintype.card I + D.card - 2) := by
  obtain ⟨p, hp⟩ := hD
  exact agreeingPairs_card_le D R p hp

omit [DecidableEq I] [Fintype G] in
/-- Distinct equal-sum tuples cannot have just one differing coordinate. -/
theorem no_single_difference {A B : I → G} (p : I)
    (hs : (∑ i, A i) = ∑ i, B i)
    (hoff : ∀ i, i ≠ p → A i = B i) : A p = B p :=
  congrFun (eq_of_sum_eq_and_eq_off p hs hoff) p

/-- These pairs differ at every slot in D, and agree at every slot outside D. -/
abbrev DifferingPairs (D : Finset I) (R : G) :=
  {AB : AgreeingPairs D R // ∀ i ∈ D, AB.val.1 i ≠ AB.val.2 i}

/-- The collision class with specified exact difference set D obeys the bound
obtained by forgetting the inequalities inside D. -/
theorem differingPairs_card_le (D : Finset I) (R : G) (hD : D.Nonempty) :
    Nat.card (DifferingPairs D R) ≤
      Fintype.card G ^ (Fintype.card I + D.card - 2) := by
  exact (Nat.card_le_card_of_injective
    (fun AB : DifferingPairs D R => AB.val) Subtype.val_injective).trans
      (agreeingPairs_card_le_of_nonempty D R hD)

omit [DecidableEq I] [Fintype G] in
/-- The exact one-slot difference class is empty, by cancellation. -/
theorem differingPairs_isEmpty_of_card_one (D : Finset I) (R : G)
    (hD : D.card = 1) : IsEmpty (DifferingPairs D R) := by
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hD
  refine ⟨fun AB => ?_⟩
  apply AB.property p (Finset.mem_singleton_self p)
  apply no_single_difference p
    (AB.val.property.1.trans AB.val.property.2.1.symm)
  intro i hi
  exact AB.val.property.2.2 i (by simpa using hi)

omit [DecidableEq I] [Fintype G] in
theorem differingPairs_card_eq_zero_of_card_one (D : Finset I) (R : G)
    (hD : D.card = 1) : Nat.card (DifferingPairs D R) = 0 := by
  exact Nat.card_eq_zero.mpr (Or.inl (differingPairs_isEmpty_of_card_one D R hD))

end Finite
end SqDH.SparseTuplePairs

#print axioms SqDH.SparseTuplePairs.freeCoordinates_injective
#print axioms SqDH.SparseTuplePairs.agreeingPairs_card_le
#print axioms SqDH.SparseTuplePairs.no_single_difference
#print axioms SqDH.SparseTuplePairs.differingPairs_card_le
#print axioms SqDH.SparseTuplePairs.differingPairs_card_eq_zero_of_card_one
