import Mathlib

/-!
Preserve the recurrence order when converting a backward connection
polynomial to a forward annihilator. A polynomial's stored degree may
lose terminal zero coefficients: the impulse sequence is the minimal
example. These statements do not implement Berlekamp--Massey.
-/
namespace SqDH.RecurrenceOrder

variable {K : Type*} [Field K]

def impulse (j : ℕ) : K := if j = 0 then 1 else 0

def annihilates (s : ℕ → K) (h : Polynomial K) : Prop :=
  ∀ k : ℕ, h.sum (fun j c => c * s (k + j)) = 0

theorem declared_reverse_coeff_zero (L : ℕ) (c : Polynomial K) :
    (c.reflect L).coeff 0 = c.coeff L := by
  simp

theorem declared_reverse_coeff_order (L : ℕ) (c : Polynomial K) :
    (c.reflect L).coeff L = c.coeff 0 := by
  simp [Polynomial.revAt_le]

theorem declared_reverse_one (L : ℕ) :
    (1 : Polynomial K).reflect L = Polynomial.X ^ L := by
  rw [← Polynomial.C_1, Polynomial.reflect_C, Polynomial.C_1, one_mul]

theorem trimmed_reverse_one : (1 : Polynomial K).reverse = 1 := by
  rw [Polynomial.reverse, Polynomial.natDegree_one, declared_reverse_one, pow_zero]

theorem impulse_forward_X :
    annihilates (impulse : ℕ → K) Polynomial.X := by
  intro k
  simp [Polynomial.sum_def, impulse]

theorem impulse_not_forward_one :
    ¬ annihilates (impulse : ℕ → K) 1 := by
  intro h
  have wrong := h 0
  simp [Polynomial.sum_def, impulse] at wrong

/-- Order one and connection polynomial one give X, not the trimmed
reverse one. Dropping the order loses the transient zero eigenvalue. -/
theorem declared_order_necessary :
    annihilates (impulse : ℕ → K) ((1 : Polynomial K).reflect 1) ∧
      ¬ annihilates (impulse : ℕ → K) ((1 : Polynomial K).reverse) := by
  rw [declared_reverse_one, pow_one, trimmed_reverse_one]
  exact ⟨impulse_forward_X, impulse_not_forward_one⟩

end SqDH.RecurrenceOrder

#print axioms SqDH.RecurrenceOrder.declared_order_necessary
#print axioms SqDH.RecurrenceOrder.declared_reverse_coeff_zero
