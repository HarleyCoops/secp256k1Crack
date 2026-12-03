import Mathlib

/-!
Iterated finite uniform averages. This proves the conversion from a
one-step deficiency contraction to a finite-horizon failure probability.
It does not assume independent rank-increase indicators: the current state
may depend on every preceding sample.
-/

open scoped BigOperators

namespace SqDH.FiniteDrift

noncomputable def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω

theorem mean_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ ω, f ω ≤ g ω) : mean f ≤ mean g := by
  apply mul_le_mul_of_nonneg_left
  · exact Finset.sum_le_sum fun ω _ => h ω
  · positivity

theorem mean_const_mul {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    mean (fun ω => c * f ω) = c * mean f := by
  unfold mean
  rw [← Finset.mul_sum]
  ring

/-- A finite progress-count bound gives the one-step contraction. -/
theorem mean_nat_deficiency_le
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (after : Ω → ℕ) (before : ℕ) (good : Ω → Prop) [DecidablePred good]
    (α : ℝ)
    (step : ∀ ω, after ω + (if good ω then 1 else 0) ≤ before)
    (progress : α * (Fintype.card Ω : ℝ) * (before : ℝ) ≤
      ((Finset.univ.filter good).card : ℝ)) :
    mean (fun ω => (after ω : ℝ)) ≤ (1 - α) * (before : ℝ) := by
  have point (ω : Ω) :
      (after ω : ℝ) + (if good ω then (1 : ℝ) else 0) ≤ (before : ℝ) := by
    exact_mod_cast step ω
  have hsum : (∑ ω, if good ω then (1 : ℝ) else 0) =
      ((Finset.univ.filter good).card : ℝ) := by simp
  have summed := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => point ω)
  rw [Finset.sum_add_distrib, hsum] at summed
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at summed
  have positive : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [mean, ← div_eq_inv_mul]
  apply (div_le_iff₀ positive).mpr
  nlinarith

noncomputable def iterateMean {S Ω : Type*} [Fintype Ω]
    (next : S → Ω → S) (payoff : S → ℝ) : ℕ → S → ℝ
  | 0, s => payoff s
  | n + 1, s => mean fun ω => iterateMean next payoff n (next s ω)

theorem iterateMean_mono {S Ω : Type*} [Fintype Ω]
    (next : S → Ω → S) {f g : S → ℝ} (h : ∀ s, f s ≤ g s)
    (n : ℕ) (s : S) : iterateMean next f n s ≤ iterateMean next g n s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => exact mean_mono fun ω => ih (next s ω)

/-- One-step conditional drift implies exponential decay from every start. -/
theorem iterateMean_le_geometric {S Ω : Type*} [Fintype Ω]
    (next : S → Ω → S) (d : S → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (drift : ∀ s, mean (fun ω => d (next s ω)) ≤ ρ * d s)
    (n : ℕ) (s : S) :
    iterateMean next d n s ≤ ρ ^ n * d s := by
  induction n generalizing s with
  | zero => simp [iterateMean]
  | succ n ih =>
    calc
      iterateMean next d (n + 1) s
          ≤ mean (fun ω => ρ ^ n * d (next s ω)) := mean_mono fun ω => ih _
      _ = ρ ^ n * mean (fun ω => d (next s ω)) := mean_const_mul _ _
      _ ≤ ρ ^ n * (ρ * d s) := mul_le_mul_of_nonneg_left (drift s) (pow_nonneg hρ _)
      _ = ρ ^ (n + 1) * d s := by rw [pow_succ]; ring

/-- A nonzero integer deficiency has size at least one, so its expected
value bounds the failure fraction over all independent uniform sample words. -/
theorem failure_fraction_le_geometric {S Ω : Type*} [Fintype Ω]
    (next : S → Ω → S) (d : S → ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (drift : ∀ s, mean (fun ω => (d (next s ω) : ℝ)) ≤ ρ * (d s : ℝ))
    (n : ℕ) (s : S) :
    iterateMean next (fun s => if d s = 0 then 0 else 1) n s
      ≤ ρ ^ n * (d s : ℝ) := by
  have hpoint (s : S) : (if d s = 0 then (0 : ℝ) else 1) ≤ (d s : ℝ) := by
    split_ifs with h
    · positivity
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact (iterateMean_mono next hpoint n s).trans
    (iterateMean_le_geometric next (fun s => (d s : ℝ)) ρ hρ drift n s)

end SqDH.FiniteDrift

#print axioms SqDH.FiniteDrift.failure_fraction_le_geometric
#print axioms SqDH.FiniteDrift.mean_nat_deficiency_le
