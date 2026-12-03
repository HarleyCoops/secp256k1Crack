import Mathlib

/-!
Arithmetic audit of the pinned upstream short-input branch. The formulas
below are transcribed from L92_Hr3, L65_Fam and L92_Count at commit
d1deb5abe008e981206ed58cbd83012b6afc3740. This file checks their arithmetic;
it does not import or verify the upstream compiler or identify its syntax
trees with the abstract full binary trees counted below.
-/

namespace SqDH.CompiledThreshold

def cutoff (m : ℕ) : ℕ :=
  max (18 * m ^ 2 + 3 * m + 1) (4 * (1544832 * m) ^ 4)

theorem cutoff_five : cutoff 5 = 14238526124970147777085440000 := by
  norm_num [cutoff]

theorem cutoff_seven : cutoff 7 = 54698721961685319700451426304 := by
  norm_num [cutoff]

theorem reduced_256_bound_below_cutoff (m : ℕ) (hm : 1 ≤ m) :
    6 * 256 + 3 * m + 1 < cutoff m := by
  have power : 1544832 * m ≤ (1544832 * m) ^ 4 := Nat.le_self_pow (by decide) _
  have bound : 4 * (1544832 * m) ^ 4 ≤ cutoff m := le_max_right _ _
  omega

/-- Every good reduced query at at most 256 field bits is on the lookup
side of the transcribed final-machine guard for arity at least two. -/
theorem reduced_query_below_cutoff
    (m bits n : ℕ) (hm : 2 ≤ m) (hbits : bits ≤ 256)
    (hlen : n ≤ 6 * bits + 3 * m + 1) : n < cutoff m := by
  have h := reduced_256_bound_below_cutoff m (by omega)
  omega

def fullTreeLeaves : ℕ → ℕ
  | 0 => 1
  | n + 1 => fullTreeLeaves n + fullTreeLeaves n

theorem fullTreeLeaves_eq (n : ℕ) : fullTreeLeaves n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fullTreeLeaves, ih, pow_succ, Nat.mul_two]

theorem seven_probe_tree_leaves (n : ℕ) :
    fullTreeLeaves (7 * n) = 2 ^ (7 * n) := fullTreeLeaves_eq _

theorem largest_lookup_tree_five :
    7 * (cutoff 5 - 1) = 99669682874791034439598079993 := by
  rw [cutoff_five]

end SqDH.CompiledThreshold

#print axioms SqDH.CompiledThreshold.reduced_query_below_cutoff
#print axioms SqDH.CompiledThreshold.fullTreeLeaves_eq
#print axioms SqDH.CompiledThreshold.largest_lookup_tree_five
