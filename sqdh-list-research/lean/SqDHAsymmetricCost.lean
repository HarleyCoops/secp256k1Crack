import Mathlib

/-!
Sharp balance of the three exponent terms in the asymmetric sparse model.
Here k = m - 2 is the number of small slots, x and y are base size
exponents, θ is the per-target contraction exponent, and s is the total
exponent budget. This is a minimization over the written cost ledger,
not a lower bound for algorithms or for contraction.
-/

namespace SqDH.AsymmetricCost

structure Feasible (k θ x y s : ℝ) : Prop where
  rare : 2 * y + k * x ≤ 1
  collect : 1 + θ - y - k * x ≤ s
  graph : y ≤ s
  solve : 2 * x ≤ s

/-- At fixed arity, the rarity and sparse solve constraints force this
minimum exponent for the stated collection bound. -/
theorem exponent_le_of_feasible
    {k θ x y s : ℝ} (hk : 0 ≤ k) (h : Feasible k θ x y s) :
    2 * (1 + 2 * θ) / (k + 4) ≤ s := by
  apply (div_le_iff₀ (by linarith : 0 < k + 4)).mpr
  have hx := mul_le_mul_of_nonneg_left h.solve hk
  nlinarith only [h.rare, h.collect, hx]

noncomputable def smallExponent (k θ : ℝ) : ℝ := (1 + 2 * θ) / (k + 4)

noncomputable def largeExponent (k θ : ℝ) : ℝ := (2 - k * θ) / (k + 4)

/-- The displayed parameter choice meets all three budgets and the rarity
boundary. A small fixed prefactor supplies the strict probabilistic margin. -/
theorem exponent_achieved {k θ : ℝ} (hk : 0 ≤ k) (hθ : 0 ≤ θ) :
    Feasible k θ (smallExponent k θ) (largeExponent k θ) (2 * smallExponent k θ) := by
  have hd : 0 < k + 4 := by linarith
  have hdn := ne_of_gt hd
  have hx : smallExponent k θ * (k + 4) = 1 + 2 * θ := by
    exact div_mul_cancel₀ _ hdn
  have hy : largeExponent k θ * (k + 4) = 2 - k * θ := by
    exact div_mul_cancel₀ _ hdn
  have hgraph : largeExponent k θ ≤ 2 * smallExponent k θ := by
    apply (mul_le_mul_iff_left₀ hd).mp
    rw [mul_assoc, hx, hy]
    nlinarith only [mul_nonneg hk hθ, hθ]
  constructor
  · apply (mul_le_mul_iff_left₀ hd).mp
    rw [add_mul, mul_assoc, mul_assoc, hx, hy]
    ring_nf
    exact le_rfl
  · apply (mul_le_mul_iff_left₀ hd).mp
    rw [sub_mul, sub_mul, mul_assoc, mul_assoc, hx, hy]
    ring_nf
    exact le_rfl
  · exact hgraph
  · exact le_rfl

/-- The achieved exponent lies below the symmetric fixed-arity balance
throughout the range where the two large slots actually grow faster. -/
theorem strict_gain {k θ : ℝ} (hk : 0 ≤ k) (hθ : (k + 2) * θ < 1) :
    2 * smallExponent k θ < 2 * (1 + θ) / (k + 3) := by
  have h3 : 0 < k + 3 := by linarith
  have h4 : 0 < k + 4 := by linarith
  rw [smallExponent, ← mul_div_assoc]
  apply (div_lt_div_iff₀ h4 h3).mpr
  nlinarith only [hθ]

end SqDH.AsymmetricCost

#print axioms SqDH.AsymmetricCost.exponent_le_of_feasible
#print axioms SqDH.AsymmetricCost.exponent_achieved
#print axioms SqDH.AsymmetricCost.strict_gain
