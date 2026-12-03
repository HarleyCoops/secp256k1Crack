import Mathlib
open scoped BigOperators

/-!
Exact quadratic cancellation for scalar and point readouts.
For odd prime q, instantiate K = ZMod q and R as fixed-length XOR bit vectors.
The input point P is known; a occurs only in the correctness hypothesis.
The sum has |K| terms. No fast global evaluation procedure is asserted.
-/
namespace SqDH.QuadraticParity

theorem quadratic_parity_readout
    {K R : Type*} [Field K] [Fintype K] [AddCommGroup R]
    (two_ne : (2 : K) ≠ 0) (char_two : ∀ x : R, x + x = 0)
    (a : K) (readout : K → R) :
    (∑ t : K, readout (2 * t * a - t ^ 2)) = readout (a ^ 2) := by
  classical
  let f : K → R := fun t => readout (2 * t * a - t ^ 2)
  have hsym (t : K) : f (2 * a - t) = f t := by
    dsimp [f]
    congr 1
    ring
  have hfixed (t : K) (ht : 2 * a - t = t) : t = a := by
    have hz : (2 : K) * (a - t) = 0 := by linear_combination ht
    have := (mul_eq_zero.mp hz).resolve_left two_ne
    exact (sub_eq_zero.mp this).symm
  have hz : ∑ t ∈ Finset.univ.erase a, f t = 0 := by
    apply Finset.sum_involution (fun t _ => 2 * a - t)
    · intro t ht
      rw [hsym]
      exact char_two _
    · intro t ht _
      exact fun he => (Finset.mem_erase.mp ht).1 (hfixed t he)
    · intro t ht
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro he
      have : t = a := by linear_combination -he
      exact (Finset.mem_erase.mp ht).1 this
    · intro t ht
      ring
  have h := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ a)
  rw [hz, zero_add] at h
  change (∑ t : K, f t) = readout (a ^ 2)
  rw [← h]
  dsimp [f]
  congr 1
  ring

theorem quadratic_parity_point_readout
    {K E R : Type*} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
    [AddCommGroup R]
    (two_ne : (2 : K) ≠ 0) (char_two : ∀ x : R, x + x = 0)
    (a : K) (G P : E) (hP : P = a • G) (readout : E → R) :
    (∑ t : K, readout ((2 * t) • P - (t ^ 2) • G)) =
      readout ((a ^ 2) • G) := by
  subst P
  simpa only [sub_smul, mul_smul] using
    quadratic_parity_readout two_ne char_two a (fun s => readout (s • G))

end SqDH.QuadraticParity
