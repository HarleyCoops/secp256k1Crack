import Mathlib

open scoped BigOperators

/-!
Algebraic interface for fundamental-cycle elimination. The selected non-tree
edges are pivot coordinates; each residual row uses its own pivot with
coefficient one and arbitrary tree-edge coefficients W. This triangular
form preserves uniform labels exactly, even when cycles share tree edges.

The statements do not construct cycles or prove a graph runtime bound.
When used probabilistically, W and the selected pivots must first be fixed
independently of the scalar labels (for example, from target points only).
-/

namespace SqDH.CycleLabelTransfer

/-- Replace pivot labels by their cycle combinations, retaining tree labels.
The inverse subtracts the same tree contribution. -/
def splitLabelShear
    {K I J : Type*} [Field K] [Fintype J] (W : Matrix I J K) :
    ((I → K) × (J → K)) ≃ ((I → K) × (J → K)) where
  toFun labels := (labels.1 + W.mulVec labels.2, labels.2)
  invFun labels := (labels.1 - W.mulVec labels.2, labels.2)
  left_inv := by
    rintro ⟨p, t⟩
    simp
  right_inv := by
    rintro ⟨r, t⟩
    simp

/-- Once a residual label vector is prescribed, the tree labels are exactly
the free coordinates of its fiber. -/
def residualLabelFiberEquiv
    {K I J : Type*} [Field K] [Fintype J] (W : Matrix I J K) (r : I → K) :
    {labels : (I → K) × (J → K) // labels.1 + W.mulVec labels.2 = r} ≃ (J → K) where
  toFun labels := labels.val.2
  invFun t := ⟨(r - W.mulVec t, t), by simp⟩
  left_inv labels := by
    apply Subtype.ext
    apply Prod.ext
    · change r - W.mulVec labels.val.2 = labels.val.1
      exact (eq_sub_of_add_eq labels.property).symm
    · rfl
  right_inv _ := rfl

/-- Every residual vector has the same number of original label vectors.
Thus uniformly independent original labels give uniformly independent
residual labels, for a fixed W. -/
theorem residual_label_fiber_card
    {K I J : Type*} [Field K] [Fintype K] [Fintype I] [Fintype J]
    (W : Matrix I J K) (r : I → K) :
    Nat.card {labels : (I → K) × (J → K) // labels.1 + W.mulVec labels.2 = r} =
      Fintype.card K ^ Fintype.card J := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun] using
    Fintype.card_congr (residualLabelFiberEquiv W r)

theorem residual_labels_surjective
    {K I J : Type*} [Field K] [Fintype J] (W : Matrix I J K) :
    Function.Surjective (fun labels : (I → K) × (J → K) =>
      labels.1 + W.mulVec labels.2) := by
  intro r
  exact ⟨(r, 0), by simp⟩

/-- Arbitrary pivot-plus-tree row operations preserve the scalar relation.
This applies to signed or nonbinary coefficients as well as incidence rows. -/
theorem combine_scalar_rows
    {K I J S : Type*} [Field K] [Fintype J] [Fintype S]
    (W : Matrix I J K) (Cp : Matrix I S K) (Ct : Matrix J S K)
    (z : S → K) (up vp : I → K) (ut vt : J → K) (a : K)
    (pivot_rows : Cp.mulVec z = up + a • vp)
    (tree_rows : Ct.mulVec z = ut + a • vt) :
    (Cp + W * Ct).mulVec z =
      (up + W.mulVec ut) + a • (vp + W.mulVec vt) := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, pivot_rows, tree_rows,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
  abel

/-- If the cycle combination cancels the large columns, only the small
columns remain, with the same transformed target labels. No rank or
nonzero-coefficient hypothesis on the remaining matrix is required. -/
theorem eliminate_large_columns
    {K I J L S : Type*} [Field K] [Fintype J] [Fintype L] [Fintype S]
    (W : Matrix I J K)
    (Ap : Matrix I L K) (At : Matrix J L K)
    (Cp : Matrix I S K) (Ct : Matrix J S K)
    (zL : L → K) (zS : S → K)
    (up vp : I → K) (ut vt : J → K) (a : K)
    (pivot_rows : Ap.mulVec zL + Cp.mulVec zS = up + a • vp)
    (tree_rows : At.mulVec zL + Ct.mulVec zS = ut + a • vt)
    (cancellation : Ap + W * At = 0) :
    (Cp + W * Ct).mulVec zS =
      (up + W.mulVec ut) + a • (vp + W.mulVec vt) := by
  have combined : (Ap + W * At).mulVec zL + (Cp + W * Ct).mulVec zS =
      (up + W.mulVec ut) + a • (vp + W.mulVec vt) := by
    calc
      _ = (Ap.mulVec zL + Cp.mulVec zS) +
          W.mulVec (At.mulVec zL + Ct.mulVec zS) := by
        simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
        abel
      _ = (up + a • vp) + W.mulVec (ut + a • vt) := by
        rw [pivot_rows, tree_rows]
      _ = _ := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_add]
        abel
  simpa only [cancellation, Matrix.zero_mulVec, zero_add] using combined

/-! The finite path calculation supplying the cancellation premise. -/

/-- Oriented incidence: one at the start and minus one at the end. -/
def edgeIncidence
    {K V : Type*} [Field K] [DecidableEq V] (s t : V) : V → K :=
  Pi.single s 1 - Pi.single t 1

/-- The final vertex of a walk specified by its start and subsequent vertices. -/
def walkEnd {V : Type*} (start : V) : List V → V
  | [] => start
  | next :: rest => walkEnd next rest

/-- Sum of the oriented incidence rows of consecutive edges in a walk. -/
def walkIncidence
    {K V : Type*} [Field K] [DecidableEq V] (start : V) : List V → (V → K)
  | [] => 0
  | next :: rest => edgeIncidence start next + walkIncidence next rest

theorem edgeIncidence_reverse
    {K V : Type*} [Field K] [DecidableEq V] (s t : V) :
    edgeIncidence (K := K) t s = -edgeIncidence s t := by
  simp only [edgeIncidence, neg_sub]

/-- Every intermediate vertex cancels, even when vertices repeat. -/
theorem walkIncidence_telescopes
    {K V : Type*} [Field K] [DecidableEq V] (start : V) (path : List V) :
    walkIncidence (K := K) start path = edgeIncidence start (walkEnd start path) := by
  induction path generalizing start with
  | nil => simp [walkIncidence, walkEnd, edgeIncidence]
  | cons next rest ih =>
      simp only [walkIncidence, walkEnd, ih, edgeIncidence]
      abel

/-- The chord minus the oriented tree walk has zero incidence. Graph validity
is separate: the algebra only needs the same start and endpoint. -/
theorem chord_minus_walk_cancels
    {K V : Type*} [Field K] [DecidableEq V] (start : V) (path : List V) :
    edgeIncidence (K := K) start (walkEnd start path) - walkIncidence start path = 0 := by
  rw [walkIncidence_telescopes, sub_self]

theorem closed_walk_cancels
    {K V : Type*} [Field K] [DecidableEq V] (start : V) (path : List V)
    (closed : walkEnd start path = start) :
    walkIncidence (K := K) start path = 0 := by
  rw [walkIncidence_telescopes, closed, edgeIncidence, sub_self]

/-- Negating every right-side column is an invertible linear change of columns. -/
def bipartiteColumnSigns
    {K L R : Type*} [Field K] : ((L ⊕ R) → K) ≃ₗ[K] ((L ⊕ R) → K) where
  toFun x := fun v => Sum.elim (fun l => x (Sum.inl l)) (fun r => -x (Sum.inr r)) v
  invFun x := fun v => Sum.elim (fun l => x (Sum.inl l)) (fun r => -x (Sum.inr r)) v
  left_inv := by
    intro x
    funext v
    cases v <;> simp
  right_inv := by
    intro x
    funext v
    cases v <;> simp
  map_add' := by
    intro x y
    funext v
    cases v <;> simp [add_comm]
  map_smul' := by
    intro a x
    funext v
    cases v <;> simp

/-- A factor-base row has plus one at both its slot-labelled endpoints. -/
def bipartiteRow
    {K L R : Type*} [Field K] [DecidableEq L] [DecidableEq R]
    (l : L) (r : R) : (L ⊕ R) → K :=
  Pi.single (Sum.inl l) 1 + Pi.single (Sum.inr r) 1

theorem bipartiteColumnSigns_row
    {K L R : Type*} [Field K] [DecidableEq L] [DecidableEq R] (l : L) (r : R) :
    bipartiteColumnSigns (bipartiteRow (K := K) l r) =
      edgeIncidence (Sum.inl l) (Sum.inr r) := by
  funext v
  cases v <;> simp [bipartiteColumnSigns, bipartiteRow, edgeIncidence, Pi.single_apply]

/-- An oriented cycle relation also cancels the original plus-plus rows.
Parallel graph edges may be represented by different values of E with the
same endpoints; neither injectivity nor distinctness of endpoints is needed. -/
theorem bipartite_rows_cancel_of_oriented
    {K L R E : Type*} [Field K] [DecidableEq L] [DecidableEq R] [Fintype E]
    (left : E → L) (right : E → R) (coeff : E → K)
    (oriented : (∑ e, coeff e • edgeIncidence (K := K)
      (Sum.inl (left e)) (Sum.inr (right e))) = 0) :
    (∑ e, coeff e • bipartiteRow (K := K) (left e) (right e)) = 0 := by
  apply (bipartiteColumnSigns (K := K) (L := L) (R := R)).injective
  simpa only [map_sum, map_smul, bipartiteColumnSigns_row, map_zero] using oriented

end SqDH.CycleLabelTransfer

#print axioms SqDH.CycleLabelTransfer.splitLabelShear
#print axioms SqDH.CycleLabelTransfer.residual_label_fiber_card
#print axioms SqDH.CycleLabelTransfer.combine_scalar_rows
#print axioms SqDH.CycleLabelTransfer.eliminate_large_columns
#print axioms SqDH.CycleLabelTransfer.walkIncidence_telescopes
#print axioms SqDH.CycleLabelTransfer.chord_minus_walk_cancels
#print axioms SqDH.CycleLabelTransfer.bipartite_rows_cancel_of_oriented
