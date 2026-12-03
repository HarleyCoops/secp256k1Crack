import Mathlib
import ECDLog.Master.Basic

/-!
Finite first and second moments for the actual affine-hash factor bases.
All sums are unnormalized. Dividing by the number of seeds identifies the
first moment and variance for the uniform distribution.
-/

namespace ECDLog.Master.SparseHashMoments

open Finset
open scoped BigOperators
open scoped Classical

noncomputable def hit (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

theorem sum_hit {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (∑ a, hit (p a)) = ((univ.filter p).card : ℝ) := by
  calc
    _ = ∑ a : A, if p a then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro a _
      by_cases ha : p a <;> simp [hit, ha]
    _ = ∑ _a ∈ univ.filter p, (1 : ℝ) := (sum_filter ..).symm
    _ = _ := by simp

theorem hit_mul (p q : Prop) : hit p * hit q = hit (p ∧ q) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [hit, hp, hq]

section Generic

variable {Ω G : Type*} [Fintype Ω] [Fintype G]

noncomputable def size (member : Ω → G → Prop) (ω : Ω) : ℝ :=
  ∑ x, hit (member ω x)

/-- Marginal counts imply the first-moment formula. -/
theorem sum_size (member : Ω → G → Prop) (p : ℝ)
    (single : ∀ x, (∑ ω, hit (member ω x)) = (Fintype.card Ω : ℝ) * p) :
    (∑ ω, size member ω) = (Fintype.card Ω : ℝ) * ((Fintype.card G : ℝ) * p) := by
  unfold size
  rw [sum_comm]
  simp [single, mul_left_comm]

/-- Pair counts bounded by the independent rate give the sharp Bernoulli
variance bound for total membership, without full independence. -/
theorem sum_centered_size_sq (member : Ω → G → Prop) (p : ℝ)
    (single : ∀ x, (∑ ω, hit (member ω x)) = (Fintype.card Ω : ℝ) * p)
    (pair : ∀ x y, x ≠ y →
      (∑ ω, hit (member ω x ∧ member ω y)) ≤ (Fintype.card Ω : ℝ) * p ^ 2) :
    (∑ ω, (size member ω - (Fintype.card G : ℝ) * p) ^ 2) ≤
      (Fintype.card Ω : ℝ) * ((Fintype.card G : ℝ) * p * (1 - p)) := by
  classical
  set S := (Fintype.card Ω : ℝ)
  set q := (Fintype.card G : ℝ)
  let c : G → G → ℝ := fun x y => ∑ ω, hit (member ω x ∧ member ω y)
  have diagonal (x : G) : c x x = S * p := by simpa [c] using single x
  have within (x : G) : (∑ y, c x y) ≤ S * p + (q - 1) * (S * p ^ 2) := by
    have hG : 1 ≤ Fintype.card G := Fintype.card_pos_iff.mpr ⟨x⟩
    calc
      _ = S * p + ∑ y ∈ univ.erase x, c x y := by
        rw [← add_sum_erase univ (c x) (mem_univ x), diagonal x]
      _ ≤ S * p + ∑ _y ∈ univ.erase x, S * p ^ 2 := by
        apply add_le_add_right
        exact sum_le_sum (fun y hy => pair x y (mem_erase.mp hy).1.symm)
      _ = _ := by
        simp only [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ x), card_univ,
          Nat.cast_sub hG, Nat.cast_one, q]
  have square_expand : (∑ ω, size member ω ^ 2) = ∑ x, ∑ y, c x y := by
    simp only [size, pow_two, sum_mul, mul_sum, hit_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm]
    simp [c, and_comm]
  have raw : (∑ ω, size member ω ^ 2) ≤ q * (S * p + (q - 1) * (S * p ^ 2)) := by
    rw [square_expand]
    exact (sum_le_sum (fun x _ => within x)).trans_eq (by simp only [sum_const,
      card_univ, nsmul_eq_mul, q])
  have linear := sum_size member p single
  have centered : (∑ ω, (size member ω - q * p) ^ 2) =
      (∑ ω, size member ω ^ 2) - 2 * (q * p) * (∑ ω, size member ω) + S * (q * p) ^ 2 := by
    simp_rw [sub_sq, mul_right_comm (2 : ℝ), sum_add_distrib, sum_sub_distrib,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, S]
  rw [centered, linear]
  linarith only [raw, show q * (S * p + (q - 1) * (S * p ^ 2)) -
    2 * (q * p) * (S * (q * p)) + S * (q * p) ^ 2 = S * (q * p * (1 - p)) by ring]

end Generic

section Affine

variable {h τ ℓ : ℕ} [Fact h.Prime]
abbrev AffineSeed (h : ℕ) := (ZMod h)ˣ × ZMod h

theorem affineSeed_card : Fintype.card (AffineSeed h) = (h - 1) * h := by
  rw [Fintype.card_prod, ZMod.card_units, ZMod.card]

theorem affine_single_moment (z : ZMod h) (hτ : τ ≤ h) :
    (∑ σ : AffineSeed h, hit (hash σ z < τ)) =
      (Fintype.card (AffineSeed h) : ℝ) * ((τ : ℝ) / h) := by
  have hpos : (0 : ℝ) < h := by exact_mod_cast (Fact.out : h.Prime).pos
  rw [sum_hit, card_hash_lt z hτ, affineSeed_card, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem affine_pair_moment {z z' : ZMod h} (distinct : z ≠ z') (hτ : τ ≤ h) :
    (∑ σ : AffineSeed h, hit (hash σ z < τ ∧ hash σ z' < τ)) ≤
      (Fintype.card (AffineSeed h) : ℝ) * ((τ : ℝ) / h) ^ 2 := by
  rw [sum_hit, card_hash_lt_pair distinct hτ, affineSeed_card, Nat.cast_mul, Nat.cast_mul]
  by_cases hzero : τ = 0
  · simp [hzero]
  have hp := (Fact.out : h.Prime)
  have hh : (1 : ℝ) < h := by exact_mod_cast hp.one_lt
  have hr : (0 : ℝ) < h := by linarith
  have hle : (τ : ℝ) ≤ h := by exact_mod_cast hτ
  have hτ' : 1 ≤ τ := Nat.one_le_iff_ne_zero.mpr hzero
  rw [Nat.cast_sub hp.one_lt.le, Nat.cast_sub hτ']
  have hb : ((τ : ℝ) - 1) * h ≤ ((h : ℝ) - 1) * τ := by nlinarith only [hle]
  have hc := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg τ : (0 : ℝ) ≤ τ)
  calc
    (τ : ℝ) * ((τ : ℝ) - 1) = ((τ : ℝ) * (((τ : ℝ) - 1) * h)) / h := by
      field_simp
    _ ≤ ((τ : ℝ) * (((h : ℝ) - 1) * τ)) / h := div_le_div_of_nonneg_right hc hr.le
    _ = ((↑h - 1) * ↑h) * (↑τ / ↑h) ^ 2 := by
      field_simp

variable {G : Type*}

theorem residueWord_injective (rep : G → Fin ℓ → Bool) (injective : Function.Injective rep)
    (modulus : 2 ^ ℓ ≤ h) :
    Function.Injective (fun x => (ofBits (rep x) : ZMod h)) := by
  intro x y he
  apply injective
  apply ofBits_injective
  have hx := ZMod.val_natCast_of_lt ((ofBits_lt_two_pow (rep x)).trans_le modulus)
  have hy := ZMod.val_natCast_of_lt ((ofBits_lt_two_pow (rep y)).trans_le modulus)
  exact hx.symm.trans ((congrArg ZMod.val he).trans hy)

variable [Fintype G]

omit [Fact h.Prime] in
theorem factorBase_card_eq_size (rep : G → Fin ℓ → Bool)
    (σ : AffineSeed h) (τ : ℕ) :
    ((factorBase rep σ τ).ncard : ℝ) = size (fun σ x => x ∈ factorBase rep σ τ) σ := by
  classical
  rw [size, sum_hit, Set.ncard_eq_toFinset_card']
  apply congrArg (fun s : Finset G => (s.card : ℝ))
  ext x
  simp

/-- The factor-base size at one slot has mean qτ/h and variance at most
(qτ/h)(1−τ/h) for the actual uniform affine-permutation seed. -/
theorem affine_factorBase_variance (rep : G → Fin ℓ → Bool)
    (injective : Function.Injective rep) (modulus : 2 ^ ℓ ≤ h) (hτ : τ ≤ h) :
    (∑ σ : AffineSeed h, (((factorBase rep σ τ).ncard : ℝ) -
        (Fintype.card G : ℝ) * ((τ : ℝ) / h)) ^ 2) ≤
      (Fintype.card (AffineSeed h) : ℝ) * ((Fintype.card G : ℝ) *
        ((τ : ℝ) / h) * (1 - (τ : ℝ) / h)) := by
  simp_rw [factorBase_card_eq_size]
  apply sum_centered_size_sq
  · intro x
    exact affine_single_moment (ofBits (rep x) : ZMod h) hτ
  · intro x y hxy
    exact affine_pair_moment (fun he => hxy (residueWord_injective rep injective modulus he)) hτ

theorem affine_factorBase_mean (rep : G → Fin ℓ → Bool) (hτ : τ ≤ h) :
    (∑ σ : AffineSeed h, ((factorBase rep σ τ).ncard : ℝ)) =
      (Fintype.card (AffineSeed h) : ℝ) * ((Fintype.card G : ℝ) * ((τ : ℝ) / h)) := by
  simp_rw [factorBase_card_eq_size]
  apply sum_size
  intro x
  exact affine_single_moment (ofBits (rep x) : ZMod h) hτ

/-- Each fixed slot of the product seed occurs with the same multiplicity.
The threshold may depend on the slot. -/
theorem slot_factorBase_variance {m : ℕ} (rep : G → Fin ℓ → Bool)
    (injective : Function.Injective rep) (modulus : 2 ^ ℓ ≤ h)
    (τ : Fin m → ℕ) (hτ : ∀ i, τ i ≤ h) (i : Fin m) :
    (∑ σ : Seed m h, (((factorBase rep (σ i) (τ i)).ncard : ℝ) -
        (Fintype.card G : ℝ) * ((τ i : ℝ) / h)) ^ 2) ≤
      (Fintype.card (Seed m h) : ℝ) * ((Fintype.card G : ℝ) *
        ((τ i : ℝ) / h) * (1 - (τ i : ℝ) / h)) := by
  classical
  let S := AffineSeed h
  let T := {j : Fin m // j ≠ i} → S
  let e : Seed m h ≃ S × T := Equiv.funSplitAt i S
  let L : ℝ := (Fintype.card G : ℝ) * ((τ i : ℝ) / h)
  let f : S → ℝ := fun σ => (((factorBase rep σ (τ i)).ncard : ℝ) - L) ^ 2
  have hsum : (∑ σ : Seed m h, f (σ i)) = (Fintype.card T : ℝ) * ∑ σ : S, f σ := by
    calc
      _ = ∑ σ : S × T, f σ.1 := Equiv.sum_comp e (fun σ : S × T => f σ.1)
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_sum]
  change (∑ σ : Seed m h, f (σ i)) ≤ (Fintype.card (Seed m h) : ℝ) *
    (L * (1 - (τ i : ℝ) / h))
  rw [hsum, Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_left (affine_factorBase_variance rep injective modulus (hτ i))
    (Nat.cast_nonneg (Fintype.card T) : (0 : ℝ) ≤ Fintype.card T)
  simpa only [f, S, L, mul_left_comm, mul_assoc] using h

/-- The actual affine product seed supplies the aggregate variance input for
sparse-base concentration, including with unequal slot means. -/
theorem sum_slot_factorBase_variance_le {m : ℕ} (rep : G → Fin ℓ → Bool)
    (injective : Function.Injective rep) (modulus : 2 ^ ℓ ≤ h)
    (τ : Fin m → ℕ) (hτ : ∀ i, τ i ≤ h) :
    (∑ σ : Seed m h, ∑ i, (((factorBase rep (σ i) (τ i)).ncard : ℝ) -
        (Fintype.card G : ℝ) * ((τ i : ℝ) / h)) ^ 2) ≤
      (Fintype.card (Seed m h) : ℝ) *
        ∑ i, (Fintype.card G : ℝ) * ((τ i : ℝ) / h) := by
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  refine (slot_factorBase_variance rep injective modulus τ hτ i).trans ?_
  have hp : (0 : ℝ) ≤ (τ i : ℝ) / h := by positivity
  have hL : 0 ≤ (Fintype.card G : ℝ) * ((τ i : ℝ) / h) := by positivity
  have hh : (1 - (τ i : ℝ) / h) ≤ 1 := by linarith
  exact mul_le_mul_of_nonneg_left
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hL) (by positivity)

end Affine

end ECDLog.Master.SparseHashMoments

#print axioms ECDLog.Master.SparseHashMoments.sum_centered_size_sq
#print axioms ECDLog.Master.SparseHashMoments.affine_factorBase_mean
#print axioms ECDLog.Master.SparseHashMoments.affine_factorBase_variance
#print axioms ECDLog.Master.SparseHashMoments.slot_factorBase_variance
#print axioms ECDLog.Master.SparseHashMoments.sum_slot_factorBase_variance_le
