import Mathlib

/-!
Arithmetic for one conservative budget in the arity-three asymmetric
construction, using the secp256k1 base-point order in SEC 2 §2.4.1.
This verifies exact integers. The graph, probability and runtime arguments
are in the associated note, and the contraction cost is a separate input.
-/

namespace SqDH.Secp256k1Ledger

def order : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
def smallSize : ℕ := 1125899906842623
def largeSize : ℕ := smallSize ^ 2
def batch : ℕ := 16 * largeSize
def residual : ℕ := 2 * smallSize + 1
def massLowerNumerator : ℕ := (largeSize - 1) ^ 2 * (smallSize - 1)
def cap : ℕ := 10384593717069692150549140077649920

theorem smallSize_root : 64 * smallSize ^ 5 ≤ order ∧
    order < 64 * (smallSize + 1) ^ 5 := by
  norm_num [order, smallSize]

/-- Worst rounded sizes still meet the small collision-mean criterion. -/
theorem rare_upper_bound :
    32 * (largeSize + 1) ^ 2 * (smallSize + 1) ≤ order := by
  norm_num [order, largeSize, smallSize]

theorem size_and_recovery_bounds :
    32 * 3 ^ 3 ≤ smallSize - 1 ∧
    2 * residual ≤ batch ∧ 2 * residual < order := by
  norm_num [order, residual, batch, largeSize, smallSize]

/-- Exact characterization of ceil(8 * batch / μ_lower). -/
theorem cap_ceiling :
    0 < massLowerNumerator ∧
    (cap - 1) * massLowerNumerator < 8 * batch * order ∧
      8 * batch * order ≤ cap * massLowerNumerator := by
  norm_num [cap, massLowerNumerator, batch, order, largeSize, smallSize]

theorem budget_magnitude :
    2 ^ 103 < batch ∧ batch < 2 ^ 104 ∧
    2 ^ 113 < cap ∧ cap < 2 ^ 114 ∧
    2 ^ 50 < residual ∧ residual < 2 ^ 51 := by
  norm_num [residual, batch, largeSize, smallSize, cap]

end SqDH.Secp256k1Ledger

#print axioms SqDH.Secp256k1Ledger.smallSize_root
#print axioms SqDH.Secp256k1Ledger.rare_upper_bound
#print axioms SqDH.Secp256k1Ledger.size_and_recovery_bounds
#print axioms SqDH.Secp256k1Ledger.cap_ceiling
#print axioms SqDH.Secp256k1Ledger.budget_magnitude
