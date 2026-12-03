import Mathlib

open scoped BigOperators Matrix
open Polynomial

namespace Semaev.CoefficientRankDrop

/-- A column-sensitive determinant degree bound. -/
theorem determinant_column_degree
    {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n (Polynomial K)) (d : n → ℕ)
    (small : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ = (∏ i : n, A (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]
      · rw [h, Units.neg_smul, one_smul, natDegree_neg]
    _ ≤ ∑ i : n, (A (σ i) i).natDegree :=
      Polynomial.natDegree_prod_le Finset.univ _
    _ ≤ ∑ i : n, d i := Finset.sum_le_sum fun i _ => small (σ i) i

/-- Every square row minor vanishes when the entire specialized matrix
fails to be injective. -/
theorem minor_det_eq_zero_of_noninjective
    {K m n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (e : n → m)
    (bad : ¬ Function.Injective A.mulVec) :
    (A.submatrix e id).det = 0 := by
  by_contra hn
  apply bad
  intro v w hv
  apply Matrix.mulVec_injective_of_det_ne_zero hn
  funext i
  change (A *ᵥ v) (e i) = (A *ᵥ w) (e i)
  exact congrFun hv (e i)

/-- A finite collection of rank-drop targets is bounded by the degree
budget of any chosen generically nonzero maximal minor. -/
theorem rank_drop_count_column_bounds
    {K m n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (P : Matrix m n (Polynomial K)) (e : n → m) (d : n → ℕ)
    (nonzero : (P.submatrix e id).det ≠ 0)
    (small : ∀ i j, (P (e i) j).natDegree ≤ d j)
    (hits : Finset K)
    (bad : ∀ t ∈ hits,
      ¬ Function.Injective (P.map (Polynomial.evalRingHom t)).mulVec) :
    hits.card ≤ ∑ j, d j := by
  classical
  calc
    hits.card ≤ (P.submatrix e id).det.roots.toFinset.card := by
      apply Finset.card_le_card
      intro t ht
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots nonzero).mpr
      change (Polynomial.evalRingHom t) (P.submatrix e id).det = 0
      rw [RingHom.map_det_submatrix]
      exact minor_det_eq_zero_of_noninjective
        (P.map (Polynomial.evalRingHom t)) e (bad t ht)
    _ ≤ (P.submatrix e id).det.roots.card := Multiset.toFinset_card_le _
    _ ≤ (P.submatrix e id).det.natDegree := Polynomial.card_roots' _
    _ ≤ ∑ j, d j := determinant_column_degree (P.submatrix e id) d small

/-- Maximum expanded entry degree in one column, with maximum of an
empty row set defined as zero. -/
def columnDegree {K m n : Type*} [Field K] [Fintype m]
    (P : Matrix m n (Polynomial K)) (j : n) : ℕ :=
  Finset.univ.sup (fun i => (P i j).natDegree)

theorem entry_degree_le_columnDegree
    {K m n : Type*} [Field K] [Fintype m]
    (P : Matrix m n (Polynomial K)) (i : m) (j : n) :
    (P i j).natDegree ≤ columnDegree P j := by
  change (P i j).natDegree ≤ Finset.univ.sup (fun k => (P k j).natDegree)
  exact Finset.le_sup (f := fun k => (P k j).natDegree) (Finset.mem_univ i)

/-- Summed column degrees cannot exceed the total expanded entry degrees. -/
theorem columnDegree_sum_le_entryDegree_sum
    {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    (P : Matrix m n (Polynomial K)) :
    (∑ j, columnDegree P j) ≤ ∑ i, ∑ j, (P i j).natDegree := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  apply Finset.sup_le
  intro i hi
  exact Finset.single_le_sum (fun k _ => Nat.zero_le ((P k j).natDegree)) hi

/-- The complete degree-accounting chain for dense polynomial matrices.
This is a representation bound, not an arithmetic-circuit gate bound. -/
theorem rank_drop_count_dense_degree
    {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq n]
    (P : Matrix m n (Polynomial K)) (e : n → m)
    (nonzero : (P.submatrix e id).det ≠ 0)
    (hits : Finset K)
    (bad : ∀ t ∈ hits,
      ¬ Function.Injective (P.map (Polynomial.evalRingHom t)).mulVec) :
    hits.card ≤ ∑ j, columnDegree P j ∧
      (∑ j, columnDegree P j) ≤ ∑ i, ∑ j, (P i j).natDegree := by
  refine ⟨?_, columnDegree_sum_le_entryDegree_sum P⟩
  exact rank_drop_count_column_bounds P e (columnDegree P) nonzero
    (fun i j => entry_degree_le_columnDegree P (e i) j) hits bad

theorem rank_drop_count_dense_slots
    {K m n : Type*} [Field K]
    [Fintype m] [Fintype n] [DecidableEq n]
    (P : Matrix m n (Polynomial K)) (e : n → m)
    (nonzero : (P.submatrix e id).det ≠ 0)
    (hits : Finset K)
    (bad : ∀ t ∈ hits,
      ¬ Function.Injective (P.map (Polynomial.evalRingHom t)).mulVec) :
    hits.card ≤ ∑ i, ∑ j, ((P i j).natDegree + 1) := by
  have h := rank_drop_count_dense_degree P e nonzero hits bad
  apply (h.1.trans h.2).trans
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  omega

end Semaev.CoefficientRankDrop
