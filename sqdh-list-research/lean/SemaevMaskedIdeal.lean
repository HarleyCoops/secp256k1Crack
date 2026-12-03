import Mathlib
import SemaevGridReadout
open scoped BigOperators
open MvPolynomial SemaevLastFall
namespace SemaevMaskedIdeal

theorem coordinate_stable_submodule_eq_bot
    {K σ : Type*} [Field K] [DecidableEq K] [Fintype σ]
    (grid : Finset K)
    (W : Submodule K ((σ → ↥grid) → K))
    (coordinateStable : ∀ i v, v ∈ W →
      (fun x : σ → ↥grid => (x i : K) * v x) ∈ W)
    (readout : ((σ → ↥grid) → K) →ₗ[K] K)
    (readout_zero : ∀ v ∈ W, readout v = 0)
    (delta_detected : ∀ x : σ → ↥grid,
      readout (fun y => if y = x then 1 else 0) ≠ 0) :
    W = ⊥ := by
  classical
  have polynomialStable : ∀ p : MvPolynomial σ K, ∀ v, v ∈ W →
      (fun x : σ → ↥grid => eval (fun i => (x i : K)) p * v x) ∈ W := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
        intro v hv
        have hfun : (fun x : σ → ↥grid => c * v x) = c • v := by
          funext x
          rfl
        simpa only [eval_C, hfun] using W.smul_mem c hv
    | add p q hp hq =>
        intro v hv
        have hfun : (fun x : σ → ↥grid => eval (fun i => (x i : K)) (p+q) * v x) =
            (fun x => eval (fun i => (x i : K)) p * v x) +
            (fun x => eval (fun i => (x i : K)) q * v x) := by
          funext x
          simp [map_add, add_mul]
        rw [hfun]
        exact W.add_mem (hp v hv) (hq v hv)
    | mul_X p i hp =>
        intro v hv
        simpa [map_mul, mul_left_comm, mul_comm, mul_assoc] using
          coordinateStable i _ (hp v hv)
  apply le_antisymm ?_ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  funext x
  let δ : (σ → ↥grid) → K := fun y => if y = x then 1 else 0
  have hloc : (fun y : σ → ↥grid => δ y * v y) ∈ W := by
    have h := polynomialStable (gridInterpolant grid δ) v hv
    simpa only [eval_gridInterpolant] using h
  have heq : (fun y : σ → ↥grid => δ y * v y) = (v x) • δ := by
    funext y
    by_cases h : y = x <;> simp [δ, h, Pi.smul_apply, smul_eq_mul]
  rw [heq] at hloc
  have hread := readout_zero _ hloc
  rw [map_smul, smul_eq_mul] at hread
  exact (mul_eq_zero.mp hread).resolve_right (delta_detected x)

end SemaevMaskedIdeal
#print axioms SemaevMaskedIdeal.coordinate_stable_submodule_eq_bot

namespace SemaevMaskedIdeal
open MvPolynomial SemaevLastFall

theorem topLagrangeWeight_ne_zero
    {F : Type*} [Field F] [DecidableEq F] (grid : Finset F) (x : ↥grid) :
    topLagrangeWeight grid x ≠ 0 := by
  have inj : Set.InjOn (id : F → F) grid := Function.injective_id.injOn
  rw [topLagrangeWeight, ← Lagrange.natDegree_basis inj x.property]
  rw [Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (Lagrange.basis_ne_zero inj x.property)

theorem masked_normal_kernel_eq_zero
    {F σ : Type*} [Field F] [DecidableEq F] [Fintype σ] [DecidableEq σ]
    (grid : Finset F) (nonempty : grid.Nonempty)
    (source : MvPolynomial σ F) (C K : ℕ)
    (wide : C + 1 < grid.card) (enoughAxes : K < Fintype.card σ)
    (maskStep : ∀ q : MvPolynomial σ F,
      (∀ i, q.degreeOf i < grid.card) →
      IsMasked (C+1) K q →
      gridNormal grid (source*q) = 0 →
      IsMasked C K q)
    (q : MvPolynomial σ F) (normal : ∀ i, q.degreeOf i < grid.card)
    (masked : IsMasked (C+1) K q)
    (killed : gridNormal grid (source*q) = 0) : q = 0 := by
  classical
  let W : Submodule F ((σ → ↥grid) → F) := {
    carrier := {v | ∃ p : MvPolynomial σ F,
      (∀ i, p.degreeOf i < grid.card) ∧ IsMasked (C+1) K p ∧
      (∀ x : σ → ↥grid, eval (fun i => (x i : F)) (source*p) = 0) ∧
      v = fun x => eval (fun i => (x i : F)) p}
    zero_mem' := by
      refine ⟨0, ?_, ?_, ?_, ?_⟩
      · intro i
        simpa using nonempty.card_pos
      · simp [IsMasked]
      · simp
      · ext x
        simp
    add_mem' := by
      rintro v w ⟨p,hp,mp,kp,rfl⟩ ⟨r,hr,mr,kr,rfl⟩
      refine ⟨p+r, ?_, isMasked_add mp mr, ?_, ?_⟩
      · intro i
        exact (degreeOf_add_le i p r).trans_lt (max_lt (hp i) (hr i))
      · intro x
        simp [mul_add, kp x, kr x]
      · ext x
        simp
    smul_mem' := by
      rintro a v ⟨p,hp,mp,kp,rfl⟩
      refine ⟨a • p, ?_, isMasked_smul a mp, ?_, ?_⟩
      · intro i
        rw [smul_eq_C_mul]
        exact (degreeOf_C_mul_le _ _ _).trans_lt (hp i)
      · intro x
        simpa [map_mul, smul_eval, mul_left_comm] using congrArg (fun z => a*z) (kp x)
      · ext x
        simp [smul_eval]
  }
  have stable : ∀ i v, v ∈ W →
      (fun x : σ → ↥grid => (x i : F)*v x) ∈ W := by
    rintro i v ⟨p,hp,mp,kp,rfl⟩
    have kn : gridNormal grid (source*p) = 0 := by
      unfold gridNormal gridInterpolant
      simp only [kp, map_zero, zero_mul, Finset.sum_const_zero]
    refine ⟨gridNormal grid (X i*p), ?_,
      isMasked_gridNormal_X_mul grid nonempty i (maskStep p hp mp kn), ?_, ?_⟩
    · intro j
      exact (degreeOf_gridInterpolant_le grid _ j).trans_lt (by omega)
    · intro x
      rw [map_mul, eval_gridNormal grid _ _ (fun j => (x j).property)]
      simpa [map_mul, mul_left_comm] using congrArg (fun z => (x i : F)*z) (kp x)
    · ext x
      simp [eval_gridNormal grid _ _ (fun j => (x j).property)]
  let ell : ((σ → ↥grid) → F) →ₗ[F] F := {
    toFun := tensorGridReadout (fun _ : σ => grid)
    map_add' := by
      intro v w
      simp [tensorGridReadout, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a v
      simp [tensorGridReadout, Finset.mul_sum, mul_left_comm]
  }
  have annihilated : ∀ v ∈ W, ell v = 0 := by
    rintro v ⟨p,hp,mp,kp,rfl⟩
    exact tensorGridReadout_kills_mask (fun _ : σ => grid) Finset.univ
      (by simpa using enoughAxes) (fun i hi => by omega) mp
  have detected : ∀ x : σ → ↥grid,
      ell (fun y => if y = x then 1 else 0) ≠ 0 := by
    intro x
    change (∑ y : σ → ↥grid, (∏ i : σ, topLagrangeWeight grid (y i)) *
      (if y = x then 1 else 0)) ≠ 0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.prod_ne_zero_iff.mpr (fun i hi => topLagrangeWeight_ne_zero grid (x i))
  have trivial : W = ⊥ :=
    coordinate_stable_submodule_eq_bot grid W stable ell annihilated detected
  have hq : (fun x : σ → ↥grid => eval (fun i => (x i : F)) q) ∈ W := by
    refine ⟨q,normal,masked,?_,rfl⟩
    intro x
    have h := congrArg (eval (fun i => (x i : F))) killed
    simpa [eval_gridNormal grid _ _ (fun i => (x i).property)] using h
  rw [trivial, Submodule.mem_bot] at hq
  apply eq_of_degreeOf_lt_of_eval_eq grid q 0 normal
  · intro i
    simpa using nonempty.card_pos
  · intro x hx
    have h := congrFun hq (fun i => ⟨x i, hx i⟩)
    simpa using h

end SemaevMaskedIdeal
#print axioms SemaevMaskedIdeal.masked_normal_kernel_eq_zero

namespace SemaevMaskedIdeal
open MvPolynomial SemaevLastFall

theorem masked_normal_witness_unique
    {F σ : Type*} [Field F] [DecidableEq F] [Fintype σ] [DecidableEq σ]
    (grid : Finset F) (nonempty : grid.Nonempty)
    (source : MvPolynomial σ F) (C K : ℕ)
    (wide : C + 1 < grid.card) (enoughAxes : K < Fintype.card σ)
    (maskStep : ∀ q : MvPolynomial σ F,
      (∀ i, q.degreeOf i < grid.card) →
      IsMasked (C+1) K q →
      gridNormal grid (source*q) = 0 →
      IsMasked C K q)
    (q r : MvPolynomial σ F)
    (qn : ∀ i, q.degreeOf i < grid.card) (rn : ∀ i, r.degreeOf i < grid.card)
    (qm : IsMasked (C+1) K q) (rm : IsMasked (C+1) K r)
    (equal : ∀ x : σ → F, (∀ i, x i ∈ grid) →
      eval x (source*q) = eval x (source*r)) : q = r := by
  apply sub_eq_zero.mp
  apply masked_normal_kernel_eq_zero grid nonempty source C K wide enoughAxes maskStep
  · intro i
    exact (degreeOf_sub_le i q r).trans_lt (max_lt (qn i) (rn i))
  · simpa [sub_eq_add_neg] using isMasked_add qm (isMasked_smul (-1 : F) rm)
  · have vanishes (x : σ → ↥grid) :
        eval (fun i => (x i : F)) (source*(q-r)) = 0 := by
      simp only [mul_sub, map_sub, equal _ (fun i => (x i).property), sub_self]
    unfold gridNormal gridInterpolant
    simp only [vanishes, map_zero, zero_mul, Finset.sum_const_zero]

end SemaevMaskedIdeal
#print axioms SemaevMaskedIdeal.masked_normal_witness_unique
