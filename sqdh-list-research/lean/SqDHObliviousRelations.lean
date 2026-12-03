import Mathlib

/-!
Finite rank-progress counts for relation collection without inspecting the
current row span. The span is used only in the analysis. Columns, group
targets and correction bits are sampled uniformly by the algorithm.
-/

open scoped BigOperators
open scoped Classical

namespace SqDH.ObliviousRelations

theorem outside_basis_count
    {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (W : Submodule K (I → K)) :
    Fintype.card I - Module.finrank K W ≤
      (Finset.univ.filter fun i : I => Pi.single i (1 : K) ∉ W).card := by
  classical
  let _ : Module.Finite K (I → K) := inferInstance
  let _ : Module.Finite K W := inferInstance
  let inside := Finset.univ.filter fun i : I => Pi.single i (1 : K) ∈ W
  have hi : LinearIndependent K (fun i : inside => (Pi.single (i : I) (1 : K) : I → K)) :=
    (Pi.linearIndependent_single_one I K).comp
      (fun i : inside => (i : I)) (fun _ _ h => Subtype.ext h)
  have hmem (i : inside) : Pi.single (i : I) (1 : K) ∈ W :=
    (Finset.mem_filter.mp i.property).2
  have hcard : inside.card ≤ Module.finrank K W := by
    have hinside : LinearIndependent K (fun i : inside => (⟨Pi.single (i : I) (1 : K), hmem i⟩ : W)) :=
      LinearIndependent.of_comp W.subtype hi
    simpa using hinside.fintype_card_le_finrank
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (p := fun i : I => Pi.single i (1 : K) ∈ W)
  change inside.card + _ = Fintype.card I at hsplit
  omega

theorem row_or_shift_extends
    {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) (row direction : V) (hdir : direction ∉ W) :
    row ∉ W ∨ row - direction ∉ W := by
  by_cases hrow : row ∈ W
  · right
    intro hshift
    apply hdir
    simpa using W.sub_mem hrow hshift
  · exact Or.inl hrow

/-- Appending one row lowers the rank deficiency by exactly the indicator
that the row was outside the previous span. -/
theorem deficiency_after_row
    {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (W : Submodule K (I → K)) (row : I → K) :
    (Fintype.card I - Module.finrank K (W ⊔ Submodule.span K {row} : Submodule K (I → K))) +
      (if row ∉ W then 1 else 0) = Fintype.card I - Module.finrank K W := by
  have bound : Module.finrank K (W ⊔ Submodule.span K {row} : Submodule K (I → K)) ≤ Fintype.card I := by
    simpa using Submodule.finrank_le (W ⊔ Submodule.span K {row})
  by_cases h : row ∉ W
  · rw [ite_eq_left h]
    have growth := Submodule.finrank_sup_span_singleton h
    omega
  · have member : row ∈ W := not_not.mp h
    have small : Submodule.span K {row} ≤ W :=
      (Submodule.span_singleton_le_iff_mem row W).mpr member
    rw [ite_eq_right h, sup_of_le_left small, add_zero]

/-- Every hit and every omitted coordinate direction produce a distinct
rank-increasing sample. The oracle itself does not see the private bit. -/
theorem omitted_directions_mul_hits_le_progress
    {K I G : Type*} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddGroup G] [Fintype G]
    (W : Submodule K (I → K)) (shift : I → G)
    (oracle : G → Option (I → K)) :
    let hits := Finset.univ.filter fun t : G => (oracle t).isSome
    let outside := Finset.univ.filter fun i : I => Pi.single i (1 : K) ∉ W
    let good := Finset.univ.filter fun sample : I × (G × Bool) =>
      let move := if sample.2.2 then shift sample.1 else 0
      let change := if sample.2.2 then Pi.single sample.1 (1 : K) else 0
      ∃ row, oracle (sample.2.1 + move) = some row ∧ row - change ∉ W
    outside.card * hits.card ≤ good.card := by
  classical
  intro hits outside good
  have hexists (item : I × G) (hitem : item ∈ outside ×ˢ hits) :
      ∃ sample : I × (G × Bool), sample ∈ good ∧ sample.1 = item.1 ∧
        sample.2.1 + (if sample.2.2 then shift sample.1 else 0) = item.2 := by
    obtain ⟨hi, ht⟩ := Finset.mem_product.mp hitem
    have hdir : Pi.single item.1 (1 : K) ∉ W := (Finset.mem_filter.mp hi).2
    have hsome : (oracle item.2).isSome := (Finset.mem_filter.mp ht).2
    obtain ⟨row, hrow⟩ := Option.isSome_iff_exists.mp hsome
    rcases row_or_shift_extends W row _ hdir with h | h
    · refine ⟨(item.1, item.2, false), ?_, rfl, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, row, by simpa using hrow,
        by simpa using h⟩
    · refine ⟨(item.1, item.2 - shift item.1, true), ?_, rfl, by simp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, row, by simpa using hrow,
        by simpa using h⟩
  choose! select hgood hindex htarget using hexists
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn select hgood ?_
  intro a ha b hb hab
  apply Prod.ext
  · rw [← hindex a ha, ← hindex b hb, hab]
  · rw [← htarget a ha, ← htarget b hb, hab]

/-- The progress count loses at most the proportion of directions already
in the row span, without choosing a direction adaptively. -/
theorem deficiency_mul_hits_le_progress
    {K I G : Type*} [Field K] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddGroup G] [Fintype G]
    (W : Submodule K (I → K)) (shift : I → G)
    (oracle : G → Option (I → K)) :
    let hits := Finset.univ.filter fun t : G => (oracle t).isSome
    let good := Finset.univ.filter fun sample : I × (G × Bool) =>
      let move := if sample.2.2 then shift sample.1 else 0
      let change := if sample.2.2 then Pi.single sample.1 (1 : K) else 0
      ∃ row, oracle (sample.2.1 + move) = some row ∧ row - change ∉ W
    (Fintype.card I - Module.finrank K W) * hits.card ≤ good.card := by
  classical
  intro hits good
  exact (Nat.mul_le_mul_right hits.card (outside_basis_count W)).trans
    (omitted_directions_mul_hits_le_progress W shift oracle)

end SqDH.ObliviousRelations

#print axioms SqDH.ObliviousRelations.outside_basis_count
#print axioms SqDH.ObliviousRelations.deficiency_after_row
#print axioms SqDH.ObliviousRelations.deficiency_mul_hits_le_progress
