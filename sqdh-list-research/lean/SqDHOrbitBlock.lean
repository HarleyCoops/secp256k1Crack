import Mathlib
open scoped BigOperators

/-!
Exact finite-block success counts for an order-three subgroup eigenvalue.
The curve-coordinate orbit key and point recovery are in separate files.
The counting specification enumerates a finite set for the proof; the
intended algorithm detects repeated ordinates among N generated points.
-/
namespace SqDH.OrbitBlock

theorem eisenstein_norm_nonneg (d e : ℤ) : 0 ≤ d ^ 2 + d * e + e ^ 2 := by
  nlinarith [sq_nonneg (2 * d + e), sq_nonneg e]

theorem eisenstein_norm_zero (d e : ℤ) (zero : d ^ 2 + d * e + e ^ 2 = 0) :
    d = 0 ∧ e = 0 := by
  have e_sq : e ^ 2 = 0 := by
    nlinarith [sq_nonneg (2 * d + e), sq_nonneg e]
  have e_zero : e = 0 := eq_zero_of_pow_eq_zero e_sq
  have d_sq : d ^ 2 = 0 := by simpa [e_zero] using zero
  exact ⟨eq_zero_of_pow_eq_zero d_sq, e_zero⟩

theorem eisenstein_norm_le (d e L : ℤ) (L_nonneg : 0 ≤ L)
    (d_bound : |d| ≤ L) (e_bound : |e| ≤ L) :
    d ^ 2 + d * e + e ^ 2 ≤ 3 * L ^ 2 := by
  have d_sq : d ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg L_nonneg] using d_bound)
  have e_sq : e ^ 2 ≤ L ^ 2 := sq_le_sq.mpr (by simpa [abs_of_nonneg L_nonneg] using e_bound)
  nlinarith [sq_nonneg (d - e)]

theorem short_eigen_relation_zero
    (q : ℕ) (eigen : ZMod q) (root : eigen ^ 2 + eigen + 1 = 0)
    (d e L : ℤ) (L_nonneg : 0 ≤ L)
    (d_bound : |d| ≤ L) (e_bound : |e| ≤ L)
    (size : 3 * L ^ 2 < (q : ℤ))
    (relation : (d : ZMod q) = eigen * (e : ZMod q)) :
    d = 0 ∧ e = 0 := by
  have residue : ((d ^ 2 + d * e + e ^ 2 : ℤ) : ZMod q) = 0 := by
    push_cast
    calc
      (d : ZMod q) ^ 2 + (d : ZMod q) * (e : ZMod q) + (e : ZMod q) ^ 2 =
          (e : ZMod q) ^ 2 * (eigen ^ 2 + eigen + 1) := by rw [relation]; ring
      _ = 0 := by rw [root, mul_zero]
  have divides : (q : ℤ) ∣ d ^ 2 + d * e + e ^ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp residue
  have zero : d ^ 2 + d * e + e ^ 2 = 0 :=
    Int.eq_zero_of_dvd_of_nonneg_of_lt (eisenstein_norm_nonneg d e)
      ((eisenstein_norm_le d e L L_nonneg d_bound e_bound).trans_lt size) divides
  exact eisenstein_norm_zero d e zero

theorem block_grid_injective
    (q N : ℕ) (eigen : ZMod q) (root : eigen ^ 2 + eigen + 1 = 0)
    (size : 3 * (N - 1) ^ 2 < q) :
    Function.Injective (fun ij : Fin N × Fin N =>
      ((ij.1 : ℕ) : ZMod q) - eigen * ((ij.2 : ℕ) : ZMod q)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ equal
  have d_bound : |((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)| ≤ ((N - 1 : ℕ) : ℤ) := by
    have hi := i.isLt
    have hi' := i'.isLt
    apply abs_le.mpr
    constructor <;> omega
  have e_bound : |((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ)| ≤ ((N - 1 : ℕ) : ℤ) := by
    have hj := j.isLt
    have hj' := j'.isLt
    apply abs_le.mpr
    constructor <;> omega
  have relation :
      ((((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) : ℤ) : ZMod q) =
        eigen * ((((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ) : ℤ) : ZMod q) := by
    push_cast
    dsimp only at equal
    linear_combination equal
  have zeros := short_eigen_relation_zero q eigen root
    (((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ))
    (((j : ℕ) : ℤ) - ((j' : ℕ) : ℤ))
    ((N - 1 : ℕ) : ℤ) (Int.natCast_nonneg _) d_bound e_bound
    (by exact_mod_cast size) relation
  apply Prod.ext
  · apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp zeros.1)
  · apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp zeros.2)

theorem shifted_collision_iff
    {K : Type*} [Field K] (a r i j eigen : K) (denominator_ne : 1 - eigen ≠ 0) :
    a + r + i = eigen * (a + r + j) ↔
      r = (eigen * j - i) / (1 - eigen) - a := by
  constructor
  · intro collision
    have equation : a + r = (eigen * j - i) / (1 - eigen) := by
      apply (eq_div_iff denominator_ne).mpr
      linear_combination collision
    linear_combination equation
  · intro shift
    have equation : a + r = (eigen * j - i) / (1 - eigen) := by
      linear_combination shift
    have multiplied := (eq_div_iff denominator_ne).mp equation
    linear_combination multiplied

theorem block_shift_injective
    (q N : ℕ) [Fact q.Prime] (eigen a : ZMod q)
    (root : eigen ^ 2 + eigen + 1 = 0) (eigen_ne_one : eigen ≠ 1)
    (size : 3 * (N - 1) ^ 2 < q) :
    Function.Injective (fun ij : Fin N × Fin N =>
      (eigen * ((ij.2 : ℕ) : ZMod q) - ((ij.1 : ℕ) : ZMod q)) /
        (1 - eigen) - a) := by
  have denominator_ne : (1 : ZMod q) - eigen ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm eigen_ne_one)
  intro ij kl equal
  apply block_grid_injective q N eigen root size
  have equation := congrArg (fun x : ZMod q => x + a) equal
  simp only [sub_add_cancel] at equation
  have numerators := (div_left_inj₀ denominator_ne).mp equation
  linear_combination -numerators

theorem block_shift_image_card
    (q N : ℕ) [Fact q.Prime] (eigen a : ZMod q)
    (root : eigen ^ 2 + eigen + 1 = 0) (eigen_ne_one : eigen ≠ 1)
    (size : 3 * (N - 1) ^ 2 < q) :
    (Finset.univ.image (fun ij : Fin N × Fin N =>
      (eigen * ((ij.2 : ℕ) : ZMod q) - ((ij.1 : ℕ) : ZMod q)) /
        (1 - eigen) - a)).card = N ^ 2 := by
  rw [Finset.card_image_of_injective _
    (block_shift_injective q N eigen a root eigen_ne_one size)]
  simp [pow_two]

theorem block_success_count
    (q N : ℕ) [Fact q.Prime] (eigen a : ZMod q)
    (root : eigen ^ 2 + eigen + 1 = 0) (eigen_ne_one : eigen ≠ 1)
    (size : 3 * (N - 1) ^ 2 < q) :
    ((Finset.univ : Finset (ZMod q)).filter (fun r =>
      ∃ i j : Fin N, a + r + ((i : ℕ) : ZMod q) =
        eigen * (a + r + ((j : ℕ) : ZMod q)))).card = N ^ 2 := by
  classical
  have denominator_ne : (1 : ZMod q) - eigen ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm eigen_ne_one)
  have sets_equal :
      (Finset.univ : Finset (ZMod q)).filter (fun r =>
        ∃ i j : Fin N, a + r + ((i : ℕ) : ZMod q) =
          eigen * (a + r + ((j : ℕ) : ZMod q))) =
      Finset.univ.image (fun ij : Fin N × Fin N =>
        (eigen * ((ij.2 : ℕ) : ZMod q) - ((ij.1 : ℕ) : ZMod q)) /
          (1 - eigen) - a) := by
    ext r
    constructor
    · intro member
      rcases (Finset.mem_filter.mp member).2 with ⟨i, j, collision⟩
      apply Finset.mem_image.mpr
      refine ⟨(i, j), Finset.mem_univ _, ?_⟩
      exact ((shifted_collision_iff a r
        ((i : ℕ) : ZMod q) ((j : ℕ) : ZMod q) eigen denominator_ne).mp collision).symm
    · intro member
      rcases Finset.mem_image.mp member with ⟨⟨i, j⟩, _, shift⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, i, j, ?_⟩
      exact (shifted_collision_iff a r
        ((i : ℕ) : ZMod q) ((j : ℕ) : ZMod q) eigen denominator_ne).mpr shift.symm
  rw [sets_equal]
  exact block_shift_image_card q N eigen a root eigen_ne_one size

end SqDH.OrbitBlock

#print axioms SqDH.OrbitBlock.short_eigen_relation_zero
#print axioms SqDH.OrbitBlock.block_grid_injective
#print axioms SqDH.OrbitBlock.shifted_collision_iff
#print axioms SqDH.OrbitBlock.block_shift_image_card
#print axioms SqDH.OrbitBlock.block_success_count
