import Mathlib

/-!
Read a single linear functional of an inverse state from a scalar recurrence.
The finite checker needs f shifted equations and at most 2f scalar moments
for a certificate of degree at most f. A normalized certificate always
exists. No vector annihilator or Berlekamp--Massey hypothesis is needed
for soundness; efficient coefficient discovery remains external.
-/

open scoped BigOperators

namespace SqDH.ScalarRecurrence

theorem preimage_mem_forward_span
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (T : Module.End K V) (injective : Function.Injective T)
    (b u : V) (preimage : T u = b) :
    u ∈ Submodule.span K (Set.range fun k : ℕ => (T ^ k) b) := by
  let W : Submodule K V := Submodule.span K (Set.range fun k : ℕ => (T ^ k) b)
  have stable : ∀ x ∈ W, T x ∈ W := by
    change W ≤ W.comap T
    apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    change T ((T ^ k) b) ∈ W
    apply Submodule.subset_span
    refine ⟨k + 1, ?_⟩
    change (T ^ (k + 1)) b = T ((T ^ k) b)
    rw [pow_succ']
    rfl
  have ker_zero : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr injective
  have comap : W.comap T = W := by
    rw [LinearMap.comap_eq_sup_ker_of_disjoint stable]
    · simp [ker_zero]
    · simp [ker_zero]
  have seed : b ∈ W := Submodule.subset_span ⟨0, by simp⟩
  have lifted : u ∈ W.comap T := by
    change T u ∈ W
    rw [preimage]
    exact seed
  rwa [comap] at lifted

theorem inverse_functional_from_scalar_recurrence
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    {d : ℕ} (T : Module.End K V) (injective : Function.Injective T)
    (b u : V) (out : V →ₗ[K] K) (h0 : K) (h : Fin d → K)
    (inverse_step : T u = b)
    (recurrence : ∀ k : ℕ,
      h0 * out ((T ^ k) b) +
        ∑ i : Fin d, h i * out ((T ^ ((i : ℕ) + 1)) ((T ^ k) b)) = 0)
    (h0_ne : h0 ≠ 0) :
    out u = -(∑ i : Fin d, h i * out ((T ^ (i : ℕ)) b)) / h0 := by
  let defect : V →ₗ[K] K :=
    h0 • out + ∑ i : Fin d, h i • (out.comp (T ^ ((i : ℕ) + 1)))
  have vanish (k : ℕ) : defect ((T ^ k) b) = 0 := by
    simpa [defect, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, smul_eq_mul] using recurrence k
  have span_killed :
      Submodule.span K (Set.range fun k : ℕ => (T ^ k) b) ≤ LinearMap.ker defect := by
    apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    exact vanish k
  have vanish_inverse : defect u = 0 :=
    span_killed (preimage_mem_forward_span T injective b u inverse_step)
  have step (i : Fin d) : (T ^ ((i : ℕ) + 1)) u = (T ^ (i : ℕ)) b := by
    rw [pow_succ]
    change (T ^ (i : ℕ)) (T u) = _
    rw [inverse_step]
  have identity :
      h0 * out u + ∑ i : Fin d, h i * out ((T ^ (i : ℕ)) b) = 0 := by
    simpa [defect, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, smul_eq_mul, step] using vanish_inverse
  apply (eq_div_iff h0_ne).mpr
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_left identity

/-- Cayley-Hamilton reduces every Krylov vector to the first f vectors. -/
theorem power_mem_finite_forward_span
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (b : V) (k : ℕ) :
    (T ^ k) b ∈ Submodule.span K
      (Set.range fun i : Fin (Module.finrank K V) => (T ^ (i : ℕ)) b) := by
  let p : Polynomial K := Polynomial.X ^ k %ₘ T.charpoly
  have degree_bound : p.degree < (Module.finrank K V : WithBot ℕ) := by
    simpa only [Polynomial.degree_eq_natDegree T.charpoly_monic.ne_zero,
      T.charpoly_natDegree] using
      Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) T.charpoly_monic
  rw [T.pow_eq_aeval_mod_charpoly k, Polynomial.aeval_endomorphism,
    Polynomial.sum_def]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  have coeff_ne : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have i_lt : i < Module.finrank K V :=
    WithBot.coe_lt_coe.mp ((Polynomial.le_degree_of_ne_zero coeff_ne).trans_lt degree_bound)
  exact Submodule.subset_span ⟨⟨i, i_lt⟩, rfl⟩

theorem preimage_mem_finite_forward_span
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (T : Module.End K V) (injective : Function.Injective T)
    (b u : V) (preimage : T u = b) :
    u ∈ Submodule.span K
      (Set.range fun i : Fin (Module.finrank K V) => (T ^ (i : ℕ)) b) := by
  have inclusion :
      Submodule.span K (Set.range fun k : ℕ => (T ^ k) b) ≤
        Submodule.span K
          (Set.range fun i : Fin (Module.finrank K V) => (T ^ (i : ℕ)) b) := by
    apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    exact power_mem_finite_forward_span T b k
  exact inclusion (preimage_mem_forward_span T injective b u preimage)

/-- Only f shifted scalar equations are required, where f is the dimension. -/
theorem inverse_functional_from_finite_recurrence
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    {d : ℕ} (T : Module.End K V) (injective : Function.Injective T)
    (b u : V) (out : V →ₗ[K] K) (h0 : K) (h : Fin d → K)
    (inverse_step : T u = b)
    (recurrence : ∀ k : Fin (Module.finrank K V),
      h0 * out ((T ^ (k : ℕ)) b) +
        ∑ i : Fin d, h i * out ((T ^ ((i : ℕ) + 1)) ((T ^ (k : ℕ)) b)) = 0)
    (h0_ne : h0 ≠ 0) :
    out u = -(∑ i : Fin d, h i * out ((T ^ (i : ℕ)) b)) / h0 := by
  let defect : V →ₗ[K] K :=
    h0 • out + ∑ i : Fin d, h i • (out.comp (T ^ ((i : ℕ) + 1)))
  have vanish (k : Fin (Module.finrank K V)) :
      defect ((T ^ (k : ℕ)) b) = 0 := by
    simpa [defect, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, smul_eq_mul] using recurrence k
  have span_killed :
      Submodule.span K
        (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) b) ≤
          LinearMap.ker defect := by
    apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    exact vanish k
  have vanish_inverse : defect u = 0 :=
    span_killed (preimage_mem_finite_forward_span T injective b u inverse_step)
  have step (i : Fin d) : (T ^ ((i : ℕ) + 1)) u = (T ^ (i : ℕ)) b := by
    rw [pow_succ]
    change (T ^ (i : ℕ)) (T u) = _
    rw [inverse_step]
  have identity :
      h0 * out u + ∑ i : Fin d, h i * out ((T ^ (i : ℕ)) b) = 0 := by
    simpa [defect, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, LinearMap.comp_apply, smul_eq_mul, step] using vanish_inverse
  apply (eq_div_iff h0_ne).mpr
  rw [mul_comm]
  exact eq_neg_of_add_eq_zero_left identity

theorem finite_recurrence_moment_bound {f d : ℕ} (degree_le : d ≤ f)
    (k : Fin f) (i : Fin d) : (k : ℕ) + (i : ℕ) + 1 < 2 * f := by
  have hk := k.isLt
  have hi := i.isLt
  omega

theorem exists_normalized_recurrence
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (T : Module.End K V) (injective : Function.Injective T)
    (b : V) (out : V →ₗ[K] K) :
    ∃ h : Fin (Module.finrank K V) → K, ∀ k : ℕ,
      out ((T ^ k) b) +
        ∑ i : Fin (Module.finrank K V),
          h i * out ((T ^ ((i : ℕ) + 1)) ((T ^ k) b)) = 0 := by
  obtain ⟨u, inverse_step⟩ := LinearMap.surjective_of_injective injective b
  obtain ⟨alpha, expansion⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (preimage_mem_finite_forward_span T injective b u inverse_step)
  have base :
      (∑ i : Fin (Module.finrank K V), alpha i • ((T ^ ((i : ℕ) + 1)) b)) = b := by
    have mapped := congrArg T expansion
    simpa only [map_sum, map_smul, pow_succ', mul_apply_eq_comp,
      inverse_step] using mapped
  have commute (k n : ℕ) :
      (T ^ k) ((T ^ n) b) = (T ^ n) ((T ^ k) b) := by
    change (T ^ k * T ^ n) b = (T ^ n * T ^ k) b
    rw [← pow_add, ← pow_add, Nat.add_comm]
  refine ⟨fun i => -alpha i, fun k => ?_⟩
  have shifted :
      (∑ i : Fin (Module.finrank K V),
        alpha i • ((T ^ ((i : ℕ) + 1)) ((T ^ k) b))) = (T ^ k) b := by
    calc
      _ = ∑ i : Fin (Module.finrank K V),
          alpha i • ((T ^ k) ((T ^ ((i : ℕ) + 1)) b)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [commute]
      _ = (T ^ k) (∑ i : Fin (Module.finrank K V),
          alpha i • ((T ^ ((i : ℕ) + 1)) b)) := by
        simp only [map_sum, map_smul]
      _ = (T ^ k) b := by rw [base]
  have scalar :
      (∑ i : Fin (Module.finrank K V),
        alpha i * out ((T ^ ((i : ℕ) + 1)) ((T ^ k) b))) =
          out ((T ^ k) b) := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg out shifted
  simp only [neg_mul, Finset.sum_neg_distrib, scalar, add_neg_cancel]

/-- This normalized Hankel system is consistent, but need not be nonsingular. -/
theorem exists_normalized_hankel_solution
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (T : Module.End K V) (injective : Function.Injective T)
    (b : V) (out : V →ₗ[K] K) :
    ∃ h : Fin (Module.finrank K V) → K,
      Matrix.mulVec
        (fun k i : Fin (Module.finrank K V) =>
          out ((T ^ ((k : ℕ) + (i : ℕ) + 1)) b)) h =
        fun k : Fin (Module.finrank K V) => -out ((T ^ (k : ℕ)) b) := by
  obtain ⟨h, recurrence⟩ := exists_normalized_recurrence T injective b out
  have combine (i k : ℕ) :
      (T ^ (i + 1)) ((T ^ k) b) = (T ^ (k + i + 1)) b := by
    rw [← mul_apply_eq_comp, ← pow_add]
    have hsum : i + 1 + k = k + i + 1 := by omega
    rw [hsum]
  refine ⟨h, funext fun k => ?_⟩
  have equation :
      out ((T ^ (k : ℕ)) b) +
        ∑ i : Fin (Module.finrank K V),
          out ((T ^ ((k : ℕ) + (i : ℕ) + 1)) b) * h i = 0 := by
    simpa only [combine, mul_comm] using recurrence (k : ℕ)
  exact eq_neg_of_add_eq_zero_right equation

def finiteRecurrenceCheck {K : Type*} [Field K] [DecidableEq K]
    (f : ℕ) {d : ℕ} (moments : ℕ → K) (h0 : K) (h : Fin d → K) : Bool :=
  decide (h0 ≠ 0 ∧ ∀ k : Fin f,
    h0 * moments k + ∑ i : Fin d, h i * moments ((i : ℕ) + 1 + (k : ℕ)) = 0)

theorem checked_inverse_functional
    {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : ℕ}
    (T : Module.End K V) (injective : Function.Injective T)
    (b u : V) (out : V →ₗ[K] K) (h0 : K) (h : Fin d → K)
    (inverse_step : T u = b)
    (passed : finiteRecurrenceCheck (Module.finrank K V)
      (fun j => out ((T ^ j) b)) h0 h = true) :
    out u = -(∑ i : Fin d, h i * out ((T ^ (i : ℕ)) b)) / h0 := by
  have checked : h0 ≠ 0 ∧ ∀ k : Fin (Module.finrank K V),
      h0 * out ((T ^ (k : ℕ)) b) +
        ∑ i : Fin d, h i * out ((T ^ ((i : ℕ) + 1 + (k : ℕ))) b) = 0 := by
    simpa [finiteRecurrenceCheck] using passed
  apply inverse_functional_from_finite_recurrence T injective b u out h0 h inverse_step
  · intro k
    simpa only [pow_add, mul_apply_eq_comp] using checked.2 k
  · exact checked.1

theorem exists_passing_recurrence_check
    {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (T : Module.End K V) (injective : Function.Injective T)
    (b : V) (out : V →ₗ[K] K) :
    ∃ h : Fin (Module.finrank K V) → K,
      finiteRecurrenceCheck (Module.finrank K V)
        (fun j => out ((T ^ j) b)) 1 h = true := by
  obtain ⟨h, recurrence⟩ := exists_normalized_recurrence T injective b out
  refine ⟨h, ?_⟩
  rw [finiteRecurrenceCheck, decide_eq_true_eq]
  refine ⟨one_ne_zero, fun k => ?_⟩
  simpa only [one_mul, pow_add, mul_apply_eq_comp] using recurrence (k : ℕ)

end SqDH.ScalarRecurrence

#print axioms SqDH.ScalarRecurrence.preimage_mem_forward_span
#print axioms SqDH.ScalarRecurrence.inverse_functional_from_scalar_recurrence
#print axioms SqDH.ScalarRecurrence.preimage_mem_finite_forward_span
#print axioms SqDH.ScalarRecurrence.inverse_functional_from_finite_recurrence
#print axioms SqDH.ScalarRecurrence.finite_recurrence_moment_bound
#print axioms SqDH.ScalarRecurrence.exists_normalized_recurrence
#print axioms SqDH.ScalarRecurrence.exists_normalized_hankel_solution
#print axioms SqDH.ScalarRecurrence.checked_inverse_functional
#print axioms SqDH.ScalarRecurrence.exists_passing_recurrence_check
