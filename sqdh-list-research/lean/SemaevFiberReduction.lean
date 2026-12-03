import Mathlib
open scoped BigOperators
namespace SemaevFiberReduction
open Polynomial

theorem fiber_kernel_eq_zero
    {K : Type*} [Field K]
    (grid : Finset K) (d : ℕ) (f q : Polynomial K)
    (sourceNonzero : f ≠ 0) (sourceDegree : f.natDegree ≤ d)
    (witnessDegree : q.degree < (grid.card - d : ℕ))
    (vanishes : ∀ x ∈ grid, (f*q).eval x = 0) : q = 0 := by
  by_contra qNonzero
  have qSmall : q.natDegree < grid.card - d :=
    (natDegree_lt_iff_degree_lt qNonzero).mpr witnessDegree
  have productSmall : (f*q).natDegree < grid.card :=
    natDegree_mul_le.trans_lt (by omega)
  have productZero : f*q = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (f*q) grid vanishes productSmall
  exact qNonzero ((mul_eq_zero.mp productZero).resolve_left sourceNonzero)

theorem fiber_multiplication_injective
    {K : Type*} [Field K]
    (grid : Finset K) (d : ℕ) (f q r : Polynomial K)
    (sourceNonzero : f ≠ 0) (sourceDegree : f.natDegree ≤ d)
    (qDegree : q.degree < (grid.card - d : ℕ))
    (rDegree : r.degree < (grid.card - d : ℕ))
    (equal : ∀ x ∈ grid, (f*q).eval x = (f*r).eval x) : q = r := by
  apply sub_eq_zero.mp
  apply fiber_kernel_eq_zero grid d f (q-r) sourceNonzero sourceDegree
  · exact (degree_sub_le q r).trans_lt (max_lt qDegree rDegree)
  · intro x hx
    simp only [mul_sub, eval_sub, equal x hx, sub_self]

theorem family_fiber_kernel_eq_zero
    {K J : Type*} [Field K]
    (grid : Finset K) (d : ℕ) (f q : J → Polynomial K)
    (sourceNonzero : ∀ j, f j ≠ 0)
    (sourceDegree : ∀ j, (f j).natDegree ≤ d)
    (witnessDegree : ∀ j, (q j).degree < (grid.card - d : ℕ))
    (vanishes : ∀ j x, x ∈ grid → ((f j)*(q j)).eval x = 0) :
    ∀ j, q j = 0 := by
  intro j
  exact fiber_kernel_eq_zero grid d (f j) (q j)
    (sourceNonzero j) (sourceDegree j) (witnessDegree j) (vanishes j)

theorem family_fiber_multiplication_injective
    {K J : Type*} [Field K]
    (grid : Finset K) (d : ℕ) (f q r : J → Polynomial K)
    (sourceNonzero : ∀ j, f j ≠ 0)
    (sourceDegree : ∀ j, (f j).natDegree ≤ d)
    (qDegree : ∀ j, (q j).degree < (grid.card - d : ℕ))
    (rDegree : ∀ j, (r j).degree < (grid.card - d : ℕ))
    (equal : ∀ j x, x ∈ grid → ((f j)*(q j)).eval x = ((f j)*(r j)).eval x) :
    q = r := by
  funext j
  exact fiber_multiplication_injective grid d (f j) (q j) (r j)
    (sourceNonzero j) (sourceDegree j) (qDegree j) (rDegree j) (equal j)

end SemaevFiberReduction
#print axioms SemaevFiberReduction.family_fiber_multiplication_injective
