import Mathlib
open scoped BigOperators

/-!
A finite counting interface for a fixed dictionary: successful seeds require
at least f accepted rows, and uniform target probes supply an incidence
upper bound. This is a lower bound for that declared row-collection model,
not for arbitrary coordinate algorithms. The interface itself does not
prove uniformity of a concrete sampler or a dictionary-construction cost.
-/
namespace SqDH.DictionaryFrontier

theorem success_card_mul_le_hits {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hits : Ω → ℕ) (f : ℕ)
    (h : ∀ ω ∈ S, f ≤ hits ω) :
    S.card * f ≤ ∑ ω : Ω, hits ω := by
  calc
    S.card * f = ∑ _ω ∈ S, f := by simp
    _ ≤ ∑ ω ∈ S, hits ω := Finset.sum_le_sum h
    _ ≤ ∑ ω : Ω, hits ω := by
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (by intro i hi hnot; exact Nat.zero_le _)

theorem success_incidence_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (S : Finset Ω) (hits : Ω → ℕ) (f q N M : ℕ)
    (h : ∀ ω ∈ S, f ≤ hits ω)
    (hinc : q * (∑ ω : Ω, hits ω) ≤ Fintype.card Ω * N * M) :
    q * (S.card * f) ≤ Fintype.card Ω * N * M := by
  exact (Nat.mul_le_mul_left q (success_card_mul_le_hits S hits f h)).trans hinc

theorem probability_yield_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (S : Finset Ω) (hits : Ω → ℕ) (f q N M : ℕ) (δ : ℝ)
    (h : ∀ ω ∈ S, f ≤ hits ω)
    (hinc : q * (∑ ω : Ω, hits ω) ≤ Fintype.card Ω * N * M)
    (hmass : δ * (Fintype.card Ω : ℝ) ≤ S.card) :
    δ * (f : ℝ) * (q : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
  have hb : (q : ℝ) * ((S.card : ℝ) * (f : ℝ)) ≤
      (Fintype.card Ω : ℝ) * (N : ℝ) * (M : ℝ) := by
    exact_mod_cast success_incidence_bound S hits f q N M h hinc
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    (Fintype.card Ω : ℝ) * (δ * (f : ℝ) * (q : ℝ)) =
        (δ * (Fintype.card Ω : ℝ)) * ((f : ℝ) * (q : ℝ)) := by ring
    _ ≤ (S.card : ℝ) * ((f : ℝ) * (q : ℝ)) :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = (q : ℝ) * ((S.card : ℝ) * (f : ℝ)) := by ring
    _ ≤ (Fintype.card Ω : ℝ) * (N : ℝ) * (M : ℝ) := hb
    _ = (Fintype.card Ω : ℝ) * ((N : ℝ) * (M : ℝ)) := by ring

theorem full_cost_square_bound (δ f q N M : ℝ)
    (hyield : δ * f * q ≤ N * M) :
    4 * (δ * f * q) ≤ (M + N)^2 := by
  nlinarith [sq_nonneg (M - N)]

theorem full_cost_sqrt_bound (δ f q N M : ℝ)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hyield : δ * f * q ≤ N * M) :
    2 * Real.sqrt (δ * f * q) ≤ M + N := by
  by_cases hp : 0 ≤ δ * f * q
  · have hs := Real.sq_sqrt hp
    have hc := full_cost_square_bound δ f q N M hyield
    have hsr := Real.sqrt_nonneg (δ * f * q)
    nlinarith
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hp)]
    linarith

end SqDH.DictionaryFrontier

#print axioms SqDH.DictionaryFrontier.probability_yield_bound
#print axioms SqDH.DictionaryFrontier.full_cost_sqrt_bound
