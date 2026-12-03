import Mathlib

/-!
A selected nonsingular square minor witnesses that the weighted normal
operator has a nonzero determinant polynomial of degree at most f. The
Schwartz--Zippel corollary bounds the singular fraction by f/q. Full row
span supplies the selected minor, without requiring the algorithm to find it.
-/

open scoped BigOperators

namespace SqDH.DiagonalPreconditioning

variable {K I J : Type*} [CommRing K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def weightedGram (C : Matrix I J K) (d : I → K) : Matrix J J K :=
  C.transpose * Matrix.diagonal d * C

def selectionWeights (e : J → I) (i : I) : K :=
  ∑ j : J, if e j = i then 1 else 0

omit [Fintype J] [DecidableEq J] in
theorem weightedGram_apply (C : Matrix I J K) (d : I → K) (a b : J) :
    weightedGram C d a b = ∑ i, C i a * d i * C i b := by
  unfold weightedGram
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

omit [DecidableEq J] in
theorem weightedGram_selection (C : Matrix I J K) (e : J → I) :
    weightedGram C (selectionWeights e) =
      (C.submatrix e id).transpose * C.submatrix e id := by
  ext a b
  simp only [weightedGram_apply, Matrix.mul_apply,
    Matrix.transpose_apply, selectionWeights, Matrix.submatrix_apply, id_eq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp

theorem det_weightedGram_selection (C : Matrix I J K) (e : J → I) :
    (weightedGram C (selectionWeights e)).det =
      ((C.submatrix e id).det)^2 := by
  rw [weightedGram_selection, Matrix.det_mul, Matrix.det_transpose, pow_two]

theorem exists_weightedGram_det_ne_zero [NoZeroDivisors K]
    (C : Matrix I J K) (e : J ↪ I)
    (hminor : (C.submatrix e id).det ≠ 0) :
    ∃ d : I → K, (weightedGram C d).det ≠ 0 := by
  refine ⟨selectionWeights e, ?_⟩
  rw [det_weightedGram_selection]
  exact pow_ne_zero 2 hminor

noncomputable def gramPolyMatrix (C : Matrix I J K) : Matrix J J (MvPolynomial I K) :=
  fun a b => ∑ i, MvPolynomial.C (C i a * C i b) * MvPolynomial.X i

noncomputable def gramDetPoly (C : Matrix I J K) : MvPolynomial I K :=
  (gramPolyMatrix C).det

omit [Fintype J] [DecidableEq J] in
theorem eval_gramPolyMatrix (C : Matrix I J K) (d : I → K) :
    (gramPolyMatrix C).map (MvPolynomial.eval d) = weightedGram C d := by
  ext a b
  simp only [Matrix.map_apply, gramPolyMatrix, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, weightedGram_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem eval_gramDetPoly (C : Matrix I J K) (d : I → K) :
    MvPolynomial.eval d (gramDetPoly C) = (weightedGram C d).det := by
  rw [gramDetPoly, RingHom.map_det]
  change ((gramPolyMatrix C).map (MvPolynomial.eval d)).det = _
  rw [eval_gramPolyMatrix]

theorem gramDetPoly_ne_zero_of_minor [NoZeroDivisors K]
    (C : Matrix I J K) (e : J ↪ I)
    (hminor : (C.submatrix e id).det ≠ 0) :
    gramDetPoly C ≠ 0 := by
  obtain ⟨d, hd⟩ := exists_weightedGram_det_ne_zero C e hminor
  intro hz
  have he := congrArg (MvPolynomial.eval d) hz
  rw [eval_gramDetPoly, map_zero] at he
  exact hd he

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem totalDegree_gramPolyMatrix [Nontrivial K] (C : Matrix I J K) (a b : J) :
    (gramPolyMatrix C a b).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add, le_refl])

omit [DecidableEq I] in
theorem totalDegree_gramDetPoly [Nontrivial K] (C : Matrix I J K) :
    (gramDetPoly C).totalDegree ≤ Fintype.card J := by
  rw [gramDetPoly, Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  calc
    _ ≤ (∏ i : J, gramPolyMatrix C (σ i) i).totalDegree := by
      simpa only [Units.smul_def] using
        MvPolynomial.totalDegree_smul_le (↑(Equiv.Perm.sign σ) : ℤ)
          (∏ i : J, gramPolyMatrix C (σ i) i)
    _ ≤ ∑ i : J, (gramPolyMatrix C (σ i) i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ _i : J, 1 := Finset.sum_le_sum (fun i _ => totalDegree_gramPolyMatrix C (σ i) i)
    _ = Fintype.card J := by simp

/-- Uniform independent diagonal entries fail with probability at most f/q.
The selected nonsingular f-by-f minor is the explicit rank witness. -/
theorem singular_fraction_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r f : ℕ}
    (C : Matrix (Fin r) (Fin f) F) (e : Fin f ↪ Fin r)
    (hminor : (C.submatrix e id).det ≠ 0) :
    (((Finset.univ.filter fun d : Fin r → F => (weightedGram C d).det = 0).card : ℚ≥0) /
      (Fintype.card F : ℚ≥0) ^ r) ≤ (f : ℚ≥0) / Fintype.card F := by
  have nonzero := gramDetPoly_ne_zero_of_minor C e hminor
  have schwarz := MvPolynomial.schwartz_zippel_totalDegree nonzero (Finset.univ : Finset F)
  have degree : (gramDetPoly C).totalDegree ≤ f := by
    simpa using totalDegree_gramDetPoly C
  calc
    _ ≤ (gramDetPoly C).totalDegree / (Fintype.card F : ℚ≥0) := by
      simpa only [Fintype.piFinset_univ, eval_gramDetPoly, Finset.card_univ] using schwarz
    _ ≤ (f : ℚ≥0) / Fintype.card F :=
      div_le_div_of_nonneg_right (by exact_mod_cast degree) (by positivity)

/-- Full row span supplies the square minor used by the diagonal bound.
The selection is used in the proof, not required as an algorithmic input. -/
theorem exists_minor_of_span_eq_top
    {F R S : Type*} [Field F] [Fintype R] [Fintype S] [DecidableEq S]
    (C : Matrix R S F)
    (full : Submodule.span F (Set.range C) = ⊤) :
    ∃ e : S ↪ R, (C.submatrix e id).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' F C
  let _ : Finite κ := Finite.of_injective a ha
  let _ : Fintype κ := Fintype.ofFinite κ
  let b : Module.Basis κ F (S → F) := Module.Basis.mk hind (by rw [hspan, full])
  have card : Fintype.card κ = Fintype.card S := by
    simpa using (Module.finrank_eq_card_basis b).symm
  let equiv : S ≃ κ := Fintype.equivOfCardEq card.symm
  let e : S ↪ R := ⟨a ∘ equiv, ha.comp equiv.injective⟩
  refine ⟨e, ?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  change LinearIndependent F (C ∘ a ∘ equiv)
  exact hind.comp equiv equiv.injective

theorem singular_fraction_le_of_span_eq_top
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r f : ℕ}
    (C : Matrix (Fin r) (Fin f) F)
    (full : Submodule.span F (Set.range C) = ⊤) :
    (((Finset.univ.filter fun d : Fin r → F => (weightedGram C d).det = 0).card : ℚ≥0) /
      (Fintype.card F : ℚ≥0) ^ r) ≤ (f : ℚ≥0) / Fintype.card F := by
  obtain ⟨e, he⟩ := exists_minor_of_span_eq_top C full
  exact singular_fraction_le C e he

end SqDH.DiagonalPreconditioning

#print axioms SqDH.DiagonalPreconditioning.det_weightedGram_selection
#print axioms SqDH.DiagonalPreconditioning.exists_weightedGram_det_ne_zero
#print axioms SqDH.DiagonalPreconditioning.gramDetPoly_ne_zero_of_minor
#print axioms SqDH.DiagonalPreconditioning.totalDegree_gramDetPoly
#print axioms SqDH.DiagonalPreconditioning.singular_fraction_le
#print axioms SqDH.DiagonalPreconditioning.singular_fraction_le_of_span_eq_top
