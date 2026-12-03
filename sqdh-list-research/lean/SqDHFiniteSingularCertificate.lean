import Mathlib
open scoped BigOperators

/-!
Finite certificates for singular scalar recurrences.
The first n shifts determine all later scalar shifts in dimension n.
This does not make a scalar recurrence a row annihilator.
The two-probe ratio theorem below therefore requires an explicit finite
Krylov-spanning certificate in addition to the scalar equations.
-/

namespace SqDH.FiniteSingularCertificate

/-- Cayley-Hamilton makes a finite list of scalar observations exhaustive. -/
theorem functional_zero_of_prefix
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : Module.End K V) (b : V) (test : V →ₗ[K] K)
    (initial : ∀ i : Fin (Module.finrank K V), test ((T ^ (i : ℕ)) b) = 0) :
    ∀ k : ℕ, test ((T ^ k) b) = 0 := by
  intro k
  let p : Polynomial K := Polynomial.X ^ k %ₘ T.charpoly
  have degree_bound : p.degree < (Module.finrank K V : WithBot ℕ) := by
    simpa only [Polynomial.degree_eq_natDegree T.charpoly_monic.ne_zero,
      T.charpoly_natDegree] using
      Polynomial.degree_modByMonic_lt (Polynomial.X ^ k) T.charpoly_monic
  rw [T.pow_eq_aeval_mod_charpoly k, Polynomial.aeval_endomorphism,
    Polynomial.sum_def, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have coeff_ne : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have i_lt : i < Module.finrank K V :=
    WithBot.coe_lt_coe.mp ((Polynomial.le_degree_of_ne_zero coeff_ne).trans_lt degree_bound)
  rw [map_smul, initial ⟨i, i_lt⟩, smul_zero]

def stencil
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K)
    (coeff : Fin d → K) (offset : ℕ) : V →ₗ[K] K :=
  ∑ i : Fin d, coeff i • (out.comp (T ^ ((i : ℕ) + offset)))

theorem stencil_on_power
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (T : Module.End K V) (out : V →ₗ[K] K)
    (coeff : Fin d → K) (offset k : ℕ) (b : V) :
    stencil T out coeff offset ((T ^ k) b) =
      ∑ i : Fin d, coeff i * out ((T ^ (k + (i : ℕ) + offset)) b) := by
  have combine (i : Fin d) :
      (T ^ ((i : ℕ) + offset)) ((T ^ k) b) =
        (T ^ (k + (i : ℕ) + offset)) b := by
    rw [← mul_apply_eq_comp, ← pow_add]
    have indices : (i : ℕ) + offset + k = k + (i : ℕ) + offset := by omega
    rw [indices]
  simp only [stencil, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, smul_eq_mul, combine]

theorem scalar_recurrence_of_prefix
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : ℕ}
    (T : Module.End K V) (b : V) (out : V →ₗ[K] K)
    (coeff : Fin d → K) (offset : ℕ)
    (initial : ∀ k : Fin (Module.finrank K V),
      (∑ i : Fin d, coeff i * out ((T ^ ((k : ℕ) + (i : ℕ) + offset)) b)) = 0) :
    ∀ k : ℕ,
      (∑ i : Fin d, coeff i * out ((T ^ (k + (i : ℕ) + offset)) b)) = 0 := by
  have finite : ∀ k : Fin (Module.finrank K V),
      stencil T out coeff offset ((T ^ (k : ℕ)) b) = 0 := by
    intro k
    rw [stencil_on_power]
    exact initial k
  intro k
  rw [← stencil_on_power]
  exact functional_zero_of_prefix T b (stencil T out coeff offset) finite k

def recurrenceCheck {K : Type*} [Field K] [DecidableEq K]
    (n offset : ℕ) {d : ℕ} (moments : ℕ → K) (coeff : Fin d → K) : Bool :=
  decide (∀ k : Fin n,
    (∑ i : Fin d, coeff i * moments ((k : ℕ) + (i : ℕ) + offset)) = 0)

theorem checked_recurrence_extends
    {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : ℕ}
    (T : Module.End K V) (b : V) (out : V →ₗ[K] K)
    (coeff : Fin d → K) (offset : ℕ)
    (passed : recurrenceCheck (Module.finrank K V) offset
      (fun j => out ((T ^ j) b)) coeff = true) :
    ∀ k : ℕ,
      (∑ i : Fin d, coeff i * out ((T ^ (k + (i : ℕ) + offset)) b)) = 0 := by
  apply scalar_recurrence_of_prefix T b out coeff offset
  simpa [recurrenceCheck] using passed

/-- The lower-degree minimality condition can be checked as full column rank
of this finite Hankel matrix; no infinite sequence test is needed. -/
theorem finite_minimality_of_hankel_injective
    {K : Type*} [Field K] (n d : ℕ) (moments : ℕ → K)
    (rank_certificate : Function.Injective
      (Matrix.mulVecLin (fun (k : Fin n) (i : Fin d) =>
        moments ((k : ℕ) + (i : ℕ))))) :
    ∀ lower : Fin d → K, lower ≠ 0 →
      ∃ k : Fin n, (∑ i : Fin d, lower i * moments ((k : ℕ) + (i : ℕ))) ≠ 0 := by
  intro lower nonzero
  by_contra no_witness
  push Not at no_witness
  apply nonzero
  apply rank_certificate
  ext k
  change (∑ i : Fin d, moments ((k : ℕ) + (i : ℕ)) * lower i) =
    ∑ i : Fin d, moments ((k : ℕ) + (i : ℕ)) * 0
  simpa only [mul_zero, Finset.sum_const_zero, mul_comm] using no_witness k

/-- Only finite tail equations and finite lower-degree minimality are used. -/
theorem denominator_ne_of_finite_minimality
    {K : Type*} [Field K] (n d : ℕ) (moments : ℕ → K)
    (coeff : Fin d → K) (coeff_ne : coeff ≠ 0)
    (tail : ∀ k : Fin n,
      (∑ i : Fin d, coeff i * moments ((k : ℕ) + (i : ℕ) + 1)) = 0)
    (minimal : ∀ lower : Fin d → K, lower ≠ 0 →
      ∃ k : Fin n, (∑ i : Fin d, lower i * moments ((k : ℕ) + (i : ℕ))) ≠ 0) :
    (∑ i : Fin d, coeff i * moments (i : ℕ)) ≠ 0 := by
  intro denominator_zero
  obtain ⟨k, witness⟩ := minimal coeff coeff_ne
  apply witness
  cases index : (k : ℕ) with
  | zero => simpa only [index, zero_add] using denominator_zero
  | succ j =>
      have j_lt : j < n := by have bound := k.isLt; omega
      simpa only [index, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using tail ⟨j, j_lt⟩

theorem two_probe_row_certificate
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : ℕ}
    (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K) (u v : V)
    (u_prefix : ∀ k : Fin (Module.finrank K V),
      (∑ i : Fin d, coeff i * out ((T ^ ((k : ℕ) + (i : ℕ) + 1)) u)) = 0)
    (v_prefix : ∀ k : Fin (Module.finrank K V),
      (∑ i : Fin d, coeff i * out ((T ^ ((k : ℕ) + (i : ℕ) + 1)) v)) = 0)
    (spanning :
      Submodule.span K (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) u) ⊔
      Submodule.span K (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) v) = ⊤) :
    stencil T out coeff 1 = 0 := by
  have u_killed :
      Submodule.span K (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) u) ≤
        LinearMap.ker (stencil T out coeff 1) := by
    apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    change stencil T out coeff 1 ((T ^ (k : ℕ)) u) = 0
    rw [stencil_on_power]
    exact u_prefix k
  have v_killed :
      Submodule.span K (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) v) ≤
        LinearMap.ker (stencil T out coeff 1) := by
    apply Submodule.span_le.mpr
    rintro x ⟨k, rfl⟩
    change stencil T out coeff 1 ((T ^ (k : ℕ)) v) = 0
    rw [stencil_on_power]
    exact v_prefix k
  have all_killed : (⊤ : Submodule K V) ≤ LinearMap.ker (stencil T out coeff 1) := by
    rw [← spanning]
    exact sup_le u_killed v_killed
  ext x
  exact all_killed (by trivial)

theorem two_probe_ratio
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : ℕ}
    (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K) (u v : V) (a : K)
    (u_prefix : ∀ k : Fin (Module.finrank K V),
      (∑ i : Fin d, coeff i * out ((T ^ ((k : ℕ) + (i : ℕ) + 1)) u)) = 0)
    (v_prefix : ∀ k : Fin (Module.finrank K V),
      (∑ i : Fin d, coeff i * out ((T ^ ((k : ℕ) + (i : ℕ) + 1)) v)) = 0)
    (spanning :
      Submodule.span K (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) u) ⊔
      Submodule.span K (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) v) = ⊤)
    (target_relation : u + a • v ∈ LinearMap.range T)
    (denominator_ne : stencil T out coeff 0 v ≠ 0) :
    -(stencil T out coeff 0 u) / stencil T out coeff 0 v = a := by
  have row_zero := two_probe_row_certificate T out coeff u v u_prefix v_prefix spanning
  obtain ⟨w, preimage⟩ := target_relation
  have shift : stencil T out coeff 0 (T w) = stencil T out coeff 1 w := by
    simp only [stencil, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Nat.add_zero, pow_succ, mul_apply_eq_comp]
  have relation : stencil T out coeff 0 (u + a • v) = 0 := by
    rw [← preimage, shift, row_zero]
    rfl
  simp only [map_add, map_smul, smul_eq_mul] at relation
  apply (div_eq_iff denominator_ne).mpr
  linear_combination -relation

/-- A finite interface. The rank and spanning hypotheses are explicit certificates:
they are not consequences of merely fitting the two scalar sequences. -/
theorem checked_two_probe_ratio
    {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {d : ℕ}
    (T : Module.End K V) (out : V →ₗ[K] K) (coeff : Fin d → K)
    (u v : V) (a : K) (coeff_ne : coeff ≠ 0)
    (u_passed : recurrenceCheck (Module.finrank K V) 1
      (fun j => out ((T ^ j) u)) coeff = true)
    (v_passed : recurrenceCheck (Module.finrank K V) 1
      (fun j => out ((T ^ j) v)) coeff = true)
    (rank_certificate : Function.Injective
      (Matrix.mulVecLin (fun (k : Fin (Module.finrank K V)) (i : Fin d) =>
        out ((T ^ ((k : ℕ) + (i : ℕ))) v))))
    (spanning :
      Submodule.span K (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) u) ⊔
      Submodule.span K (Set.range fun k : Fin (Module.finrank K V) => (T ^ (k : ℕ)) v) = ⊤)
    (target_relation : u + a • v ∈ LinearMap.range T) :
    -(∑ i : Fin d, coeff i * out ((T ^ (i : ℕ)) u)) /
      (∑ i : Fin d, coeff i * out ((T ^ (i : ℕ)) v)) = a := by
  have u_initial : ∀ k : Fin (Module.finrank K V),
      (∑ i : Fin d, coeff i * out ((T ^ ((k : ℕ) + (i : ℕ) + 1)) u)) = 0 := by
    simpa [recurrenceCheck] using u_passed
  have v_initial : ∀ k : Fin (Module.finrank K V),
      (∑ i : Fin d, coeff i * out ((T ^ ((k : ℕ) + (i : ℕ) + 1)) v)) = 0 := by
    simpa [recurrenceCheck] using v_passed
  have minimal := finite_minimality_of_hankel_injective
    (Module.finrank K V) d (fun j => out ((T ^ j) v)) rank_certificate
  have denominator_ne := denominator_ne_of_finite_minimality
    (Module.finrank K V) d (fun j => out ((T ^ j) v)) coeff coeff_ne v_initial minimal
  have denominator_stencil : stencil T out coeff 0 v ≠ 0 := by
    simpa only [stencil, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Nat.add_zero, smul_eq_mul] using denominator_ne
  have recovered := two_probe_ratio T out coeff u v a u_initial v_initial
    spanning target_relation denominator_stencil
  simpa only [stencil, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Nat.add_zero, smul_eq_mul] using recovered

#print axioms checked_two_probe_ratio

theorem moment_bound {n d : ℕ} (degree_le : d ≤ n) (k : Fin n) (i : Fin d) :
    (k : ℕ) + (i : ℕ) + 1 < 2 * n := by
  have hk := k.isLt
  have hi := i.isLt
  omega

#print axioms functional_zero_of_prefix
#print axioms scalar_recurrence_of_prefix
#print axioms checked_recurrence_extends
#print axioms finite_minimality_of_hankel_injective
#print axioms denominator_ne_of_finite_minimality
#print axioms two_probe_row_certificate
#print axioms two_probe_ratio

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- Scalar probes alone are insufficient, even for an explicit outer-product operator over F₅.
The vector is both in the kernel and image, but its output is nonzero.
Thus u=0, a=1 and this v pass the scalar X-recurrence while the ratio is wrong. -/
theorem symmetric_two_probe_counterexample :
    ∃ (T : Module.End (ZMod 5) (Fin 2 → ZMod 5))
      (out : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5)
      (v : Fin 2 → ZMod 5),
      T v = 0 ∧ v ∈ LinearMap.range T ∧ out v = 1 ∧
      (∀ k : ℕ, out ((T ^ (k + 1)) v) = 0) ∧
      -(out (0 : Fin 2 → ZMod 5)) / out v ≠ 1 := by
  let v : Fin 2 → ZMod 5 := ![1, 2]
  let C : Matrix (Fin 2) (Fin 2) (ZMod 5) := fun i j => v i * v j
  let T : Module.End (ZMod 5) (Fin 2 → ZMod 5) := C.mulVecLin
  let out : (Fin 2 → ZMod 5) →ₗ[ZMod 5] ZMod 5 := LinearMap.proj 0
  have killed : T v = 0 := by
    change C.mulVec v = 0
    ext i
    fin_cases i <;>
      norm_num [C, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> decide
  have in_range : v ∈ LinearMap.range T := by
    refine ⟨![1, 0], ?_⟩
    change C.mulVec ![1, 0] = v
    ext i
    fin_cases i <;>
      norm_num [C, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have output : out v = 1 := rfl
  refine ⟨T, out, v, killed, in_range, output, ?_, ?_⟩
  · intro k
    rw [pow_succ]
    change out ((T ^ k) (T v)) = 0
    rw [killed, map_zero, map_zero]
  · rw [map_zero, output]
    norm_num

#print axioms symmetric_two_probe_counterexample

end SqDH.FiniteSingularCertificate
