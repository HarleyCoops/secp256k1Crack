import Mathlib
import SemaevGeometry
import SemaevGridReduction

/-!
# Bulk elimination in the cohomological coefficient test

For the paper's angular band [H,N-1], put w=N-H-d>0. The coefficient
map has (w+d)^k (b+1)^m columns and w^k (b+d+1)^m rows. Angular
multipliers in [H,N-d-1], with all exterior exponents at most b, form a
no-wrap bulk of w^k (b+1)^m columns. The row obtained by adding d on
every axis is its pivot. The full corner coefficient of the face is 1.

The exact residual dimensions are therefore:
  columns = ((w+d)^k-w^k) (b+1)^m,
  rows    = w^k ((b+d+1)^m-(b+1)^m).
For k=m=1 these are d(b+1) columns and wd rows.

After reversing the bulk coefficient box, the pivot block is truncated
multiplication by the reversed face, whose constant coefficient is 1.
The finite reciprocal and Newton identities below give exact algebraic
inversion on that box. Schur elimination preserves all right-hand-side
solutions and injectivity. Thus the paper's injectivity certificate can
certify a residual block once its coefficient-map identification is supplied.

Checked here: triangular determinant, no-wrap grid identities, reversed
coefficient entries, finite reciprocal and Newton precision, abstract Schur
reconstruction, and arithmetic dimension identities. The geometric theorem,
the finite rectangle enumeration, and a complete solver cost model are not
reproved or assumed as new axioms here. Coefficient support/order hypotheses
are explicit in the statements.

The paper fixes N=r*d, d=2^(r-1); fixing arity and letting N grow independently
is a different regime. The algebraic block identities allow that regime, but
the current paper-specialized Lean injectivity export must be generalized
before it supplies the same geometric certificate there.

These statements prove exact compression, not a faster index-calculus
algorithm. Source construction, grid conversion, Schur applications/fill, and
root extraction still have costs. The full-grid kernel/root equivalence below
is exact; it does not include an efficient method for finding that kernel. In particular, injectivity with exterior
variables retained formally is not a test for existence of a grid root.

A separate adjugate/Bezout identity supports target-family preprocessing:
instantiate its coefficient ring as K[t]. It takes the Bezout certificate
explicitly; the geometric full-rank-to-certificate bridge is not formalized.

Source: ../SemaevRectangularSlice.lean and
../../semaev-last-fall-paper/semaev-last-fall-eprint.tex, coefficient-test section.
-/


namespace Semaev.CoefficientBulkPivot

open scoped BigOperators
open MvPolynomial
variable {σ J K : Type*} [CommRing K] [Fintype J] [LinearOrder J]

noncomputable def bulkMatrix (F : MvPolynomial σ K) (δ : σ →₀ ℕ)
    (e : J → σ →₀ ℕ) : Matrix J J K :=
  fun i j => (monomial (e j) 1 * F).coeff (e i + δ)

omit [Fintype J] in
theorem bulk_upper (F : MvPolynomial σ K) (δ : σ →₀ ℕ)
    (e : J → σ →₀ ℕ)
    (hdeg : ∀ u, F.coeff u ≠ 0 → u ≤ δ)
    (horder : ∀ i j, e i ≤ e j → i ≤ j) :
    (bulkMatrix F δ e).IsUpperTriangular := by
  classical
  intro i j hij
  change (monomial (e j) 1 * F).coeff (e i + δ) = 0
  rw [coeff_monomial_mul']
  split_ifs with h
  · have hz : F.coeff (e i + δ - e j) = 0 := by
      by_contra hn
      have hd := hdeg _ hn
      have he : e i ≤ e j := by
        intro a
        have ha := hd a
        simp only [Finsupp.tsub_apply, Finsupp.add_apply] at ha
        omega
      exact (not_le_of_gt hij) (horder i j he)
    simp [hz]
  · rfl

omit [Fintype J] [LinearOrder J] in
theorem bulk_diag (F : MvPolynomial σ K) (δ : σ →₀ ℕ)
    (e : J → σ →₀ ℕ) (hcorner : F.coeff δ = 1) (i : J) :
    bulkMatrix F δ e i i = 1 := by
  simp [bulkMatrix, hcorner]

theorem bulk_det_one (F : MvPolynomial σ K) (δ : σ →₀ ℕ)
    (e : J → σ →₀ ℕ)
    (hdeg : ∀ u, F.coeff u ≠ 0 → u ≤ δ)
    (horder : ∀ i j, e i ≤ e j → i ≤ j)
    (hcorner : F.coeff δ = 1) :
    (bulkMatrix F δ e).det = 1 := by
  classical
  rw [Matrix.det_of_isUpperTriangular (bulk_upper F δ e hdeg horder)]
  simp [bulk_diag F δ e hcorner]

theorem no_wrap_bounds {N H d a f : ℕ}
    (hlo : H ≤ a) (hhi : a + d < N) (hf : f ≤ d) :
    a + f < N ∧ H + d ≤ a + d ∧ a + d < N := by
  omega

open SemaevLastFall SemaevGeometry

/-- Only the angular axes are reduced; R may retain all exterior polynomials. -/
theorem angularRemainder_no_wrap
    {R I L : Type*} [CommRing R] [Nontrivial R] [Fintype I]
    (g : Polynomial R) (hg : g.Monic) (terms : Finset L)
    (exponent : L → I → ℕ) (coefficient : L → R)
    (small : ∀ l ∈ terms, ∀ i, exponent l i < g.natDegree)
    (a : I → Fin g.natDegree) :
    angularRemainderCoeffs g terms exponent coefficient a =
      ∑ l ∈ terms, coefficient l * ∏ i,
        ((Polynomial.X : Polynomial R) ^ exponent l i).coeff (a i).val := by
  classical
  unfold angularRemainderCoeffs
  apply Finset.sum_congr rfl
  intro l hl
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hpow : (Polynomial.X : Polynomial R) ^ exponent l i %ₘ g =
      Polynomial.X ^ exponent l i := by
    apply (Polynomial.modByMonic_eq_self_iff hg).mpr
    rw [Polynomial.degree_eq_natDegree hg.ne_zero]
    exact lt_of_le_of_lt (Polynomial.degree_X_pow_le _) (by exact_mod_cast small l hl i)
  rw [hpow]

theorem gridNormal_eq_self_of_small
    {F σ : Type*} [Field F] [Fintype σ] [DecidableEq F]
    (grid : Finset F) (hn : grid.Nonempty) (f : MvPolynomial σ F)
    (small : ∀ i, f.degreeOf i < grid.card) :
    gridNormal grid f = f := by
  apply eq_of_degreeOf_lt_of_eval_eq grid
  · intro i
    exact (degreeOf_gridInterpolant_le grid _ i).trans_lt (by have := hn.card_pos; omega)
  · exact small
  · intro x hx
    exact eval_gridNormal grid f x hx

theorem gridNormal_monomial_mul_eq
    {F σ : Type*} [Field F] [Fintype σ] [DecidableEq F]
    (grid : Finset F) (hn : grid.Nonempty) (f : MvPolynomial σ F)
    (δ e : σ →₀ ℕ)
    (hdeg : ∀ u, f.coeff u ≠ 0 → u ≤ δ)
    (small : ∀ i, e i + δ i < grid.card) :
    gridNormal grid (monomial e 1 * f) = monomial e 1 * f := by
  apply gridNormal_eq_self_of_small grid hn
  intro i
  have hf : f.degreeOf i ≤ δ i :=
    degreeOf_le_iff.mpr fun u hu => hdeg u (mem_support_iff.mp hu) i
  apply (degreeOf_mul_le i _ _).trans_lt
  rw [degreeOf_monomial_eq e i one_ne_zero]
  exact (Nat.add_le_add_left hf _).trans_lt (small i)


/-- The determinant remains 1 in the actual all-axis grid normal form. -/
theorem grid_bulk_det_one
    {F σ J : Type*} [Field F] [Fintype σ] [DecidableEq F]
    [Fintype J] [LinearOrder J]
    (grid : Finset F) (hn : grid.Nonempty) (f : MvPolynomial σ F)
    (δ : σ →₀ ℕ) (e : J → σ →₀ ℕ)
    (hdeg : ∀ u, f.coeff u ≠ 0 → u ≤ δ)
    (horder : ∀ i j, e i ≤ e j → i ≤ j)
    (hcorner : f.coeff δ = 1)
    (small : ∀ j i, e j i + δ i < grid.card) :
    Matrix.det (fun i j : J =>
      (gridNormal grid (monomial (e j) 1 * f)).coeff (e i + δ)) = 1 := by
  classical
  have heq :
      (fun i j => (gridNormal grid (monomial (e j) 1 * f)).coeff (e i + δ)) =
      bulkMatrix f δ e := by
    funext i j
    rw [gridNormal_monomial_mul_eq grid hn f δ (e j) hdeg (small j)]
    rfl
  rw [heq]
  exact bulk_det_one f δ e hdeg horder hcorner

/-- Full-grid multiplication has a nonzero normal kernel precisely when the
source has a grid root. This is separate from the injective rectangular test.
A Semaev grid root still requires rational lift/sign checks to give a relation. -/
theorem fullGrid_nonzero_kernel_iff_root
    {F σ : Type*} [Field F] [Fintype σ] [DecidableEq F]
    (grid : Finset F) (hn : grid.Nonempty) (f : MvPolynomial σ F) :
    (∃ q : MvPolynomial σ F,
      (∀ i, q.degreeOf i < grid.card) ∧ q ≠ 0 ∧ gridNormal grid (f * q) = 0) ↔
    ∃ x : σ → ↥grid, eval (fun i => (x i : F)) f = 0 := by
  classical
  constructor
  · rintro ⟨q, hsmall, hne, hkernel⟩
    have hex : ∃ x : σ → ↥grid, eval (fun i => (x i : F)) q ≠ 0 := by
      by_contra h
      push Not at h
      apply hne
      apply eq_of_degreeOf_lt_of_eval_eq grid q 0 hsmall
      · intro i
        simpa using hn.card_pos
      · intro x hx
        simpa using h (fun i => ⟨x i, hx i⟩)
    obtain ⟨x, hx⟩ := hex
    refine ⟨x, ?_⟩
    have he := congrArg (eval (fun i => (x i : F))) hkernel
    rw [eval_gridNormal grid (f*q) _ (fun i => (x i).property)] at he
    simp only [map_mul, map_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hx
  · rintro ⟨x, hx⟩
    let values : (σ → ↥grid) → F := fun y => if y = x then 1 else 0
    let q : MvPolynomial σ F := gridInterpolant grid values
    have hsmall : ∀ i, q.degreeOf i < grid.card := by
      intro i
      exact (degreeOf_gridInterpolant_le grid values i).trans_lt
        (by have := hn.card_pos; omega)
    have hne : q ≠ 0 := by
      intro hz
      have he := eval_gridInterpolant grid values x
      rw [show gridInterpolant grid values = 0 from hz] at he
      simp [values] at he
    refine ⟨q, hsmall, hne, ?_⟩
    have heval : ∀ y : σ → F, (∀ i, y i ∈ grid) → eval y (f*q) = eval y 0 := by
      intro y hy
      let z : σ → ↥grid := fun i => ⟨y i, hy i⟩
      have hq : eval y q = values z := eval_gridInterpolant grid values z
      rw [map_mul, hq, map_zero]
      by_cases hz : z = x
      · have hf : eval y f = 0 := by
          simpa only [← hz] using hx
        rw [hf, zero_mul]
      · simp [values, hz]
    rw [gridNormal_eq_of_eval_eq grid hn (f*q) 0 heval]
    apply gridNormal_eq_self_of_small grid hn
    intro i
    simpa using hn.card_pos


theorem reversed_le_iff {σ : Type*} (cap a b : σ →₀ ℕ)
    (ha : a ≤ cap) (hb : b ≤ cap) :
    cap - b ≤ cap - a ↔ a ≤ b := by
  constructor
  · intro h i
    have hh := h i
    have hai := ha i
    have hbi := hb i
    simp only [Finsupp.tsub_apply] at hh
    omega
  · intro h i
    have hh := h i
    simp only [Finsupp.tsub_apply]
    omega

theorem reversed_difference {σ : Type*} (cap a b : σ →₀ ℕ)
    (ha : a ≤ cap) (hb : b ≤ cap) :
    (cap - a) - (cap - b) = b - a := by
  ext i
  have hai := ha i
  have hbi := hb i
  simp only [Finsupp.tsub_apply]
  omega

theorem corner_shiftedCoeff_reversal
    {σ K : Type*} [CommRing K]
    (F : MvPolynomial σ K) (δ cap a b : σ →₀ ℕ)
    (hdeg : ∀ u, F.coeff u ≠ 0 → u ≤ δ)
    (ha : a ≤ cap) (hb : b ≤ cap) :
    (monomial b 1 * F).coeff (a + δ) =
      if cap - b ≤ cap - a then
        if (cap - a) - (cap - b) ≤ δ then
          F.coeff (δ - ((cap - a) - (cap - b)))
        else 0
      else 0 := by
  classical
  have fits : b ≤ a + δ ↔ b - a ≤ δ := by
    constructor <;> intro h i <;>
      have hh := h i <;>
      simp only [Finsupp.tsub_apply, Finsupp.add_apply] at * <;> omega
  rw [coeff_monomial_mul', reversed_difference cap a b ha hb]
  by_cases hab : a ≤ b
  · rw [ite_eq_left ((reversed_le_iff cap a b ha hb).mpr hab)]
    have he : δ - (b - a) = a + δ - b := by
      ext i
      have hh := hab i
      simp only [Finsupp.tsub_apply, Finsupp.add_apply]
      omega
    rw [he]
    by_cases h : b ≤ a + δ
    · rw [ite_eq_left h, ite_eq_left (fits.mp h), one_mul]
    · rw [ite_eq_right h, ite_eq_right (fun ht => h (fits.mpr ht))]
  · rw [ite_eq_right (fun h => hab ((reversed_le_iff cap a b ha hb).mp h))]
    split_ifs with h
    · have hz : F.coeff (a + δ - b) = 0 := by
        by_contra hn
        have hd := hdeg _ hn
        apply hab
        intro i
        have hh := hd i
        simp only [Finsupp.tsub_apply, Finsupp.add_apply] at hh
        omega
      simp [hz]
    · rfl

/-- Reverse the coefficient box with corner δ, and extend by zero. -/
noncomputable def revF {σ K : Type*} [CommRing K]
    (F : MvPolynomial σ K) (δ : σ →₀ ℕ) : MvPowerSeries σ K := by
  classical
  exact fun u => if u ≤ δ then F.coeff (δ-u) else 0

@[simp] theorem coeff_revF {σ K : Type*} [CommRing K]
    (F : MvPolynomial σ K) (δ u : σ →₀ ℕ) :
    MvPowerSeries.coeff u (revF F δ) =
      if u ≤ δ then F.coeff (δ-u) else 0 := by
  classical
  rfl

/-- The actual polynomial bulk entries are reversed convolution entries. -/
theorem corner_shiftedCoeff_eq_reversedSeries
    {σ K : Type*} [CommRing K]
    (F : MvPolynomial σ K) (δ cap a b : σ →₀ ℕ)
    (hdeg : ∀ u, F.coeff u ≠ 0 → u ≤ δ)
    (ha : a ≤ cap) (hb : b ≤ cap) :
    (monomial b 1 * F).coeff (a+δ) =
      MvPowerSeries.coeff (cap-a)
        (MvPowerSeries.monomial (cap-b) 1 * revF F δ) := by
  classical
  simpa only [MvPowerSeries.coeff_monomial_mul, coeff_revF, one_mul] using
    corner_shiftedCoeff_reversal F δ cap a b hdeg ha hb

@[simp] theorem constantCoeff_revF {σ K : Type*} [CommRing K]
    (F : MvPolynomial σ K) (δ : σ →₀ ℕ) :
    MvPowerSeries.constantCoeff (revF F δ) = F.coeff δ := by
  change MvPowerSeries.coeff 0 (revF F δ) = _
  rw [coeff_revF]
  simp

theorem constantCoeff_revF_eq_one {σ K : Type*} [CommRing K]
    (F : MvPolynomial σ K) (δ : σ →₀ ℕ) (corner : F.coeff δ = 1) :
    MvPowerSeries.constantCoeff (revF F δ) = 1 := by
  rw [constantCoeff_revF, corner]

/-- Inversion needs no target-dependent scalar division. -/
theorem revF_isUnit {σ K : Type*} [CommRing K]
    (F : MvPolynomial σ K) (δ : σ →₀ ℕ) (corner : F.coeff δ = 1) :
    IsUnit (revF F δ) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [constantCoeff_revF, corner]
  exact isUnit_one

theorem revF_mul_invOfUnit {σ K : Type*} [CommRing K]
    (F : MvPolynomial σ K) (δ : σ →₀ ℕ) (corner : F.coeff δ = 1) :
    revF F δ * (revF F δ).invOfUnit 1 = 1 := by
  apply MvPowerSeries.mul_invOfUnit
  exact constantCoeff_revF_eq_one F δ corner

end Semaev.CoefficientBulkPivot

namespace Semaev.CoefficientSchur

variable {K X Y A B : Type*} [Field K]
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

def block (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B) :
    X × Y →ₗ[K] A × B :=
  ((T.toLinearMap.comp (LinearMap.fst K X Y)) +
      U.comp (LinearMap.snd K X Y)).prod
    (V.comp (LinearMap.fst K X Y) + W.comp (LinearMap.snd K X Y))

def schur (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B) : Y →ₗ[K] B :=
  W - V.comp (T.symm.toLinearMap.comp U)

@[simp] theorem block_apply (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B) (x : X) (y : Y) :
    block T U V W (x,y) = (T x + U y, V x + W y) := rfl

@[simp] theorem schur_apply (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B) (y : Y) :
    schur T U V W y = W y - V (T.symm (U y)) := rfl

/-- Exact reconstruction for every right-hand side, not only the zero system. -/
theorem block_eq_iff (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B)
    (x : X) (y : Y) (a : A) (b : B) :
    block T U V W (x,y) = (a,b) ↔
      x = T.symm (a - U y) ∧
        schur T U V W y = b - V (T.symm a) := by
  simp only [block_apply, Prod.mk.injEq, schur_apply]
  constructor
  · rintro ⟨h₁,h₂⟩
    have hx : x = T.symm (a - U y) := by
      apply T.injective
      rw [T.apply_symm_apply]
      exact eq_sub_iff_add_eq.mpr h₁
    refine ⟨hx, ?_⟩
    rw [hx, map_sub, map_sub] at h₂
    apply eq_sub_iff_add_eq.mpr
    calc
      (W y - V (T.symm (U y))) + V (T.symm a) =
          (V (T.symm a) - V (T.symm (U y))) + W y := by abel
      _ = b := h₂
  · rintro ⟨hx, hs⟩
    subst x
    constructor
    · simp
    · simp only [map_sub]
      calc
        (V (T.symm a) - V (T.symm (U y))) + W y =
            (W y - V (T.symm (U y))) + V (T.symm a) := by abel
        _ = b := eq_sub_iff_add_eq.mp hs

theorem block_zero_iff (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B) (x : X) (y : Y) :
    block T U V W (x,y) = 0 ↔
      x = -(T.symm (U y)) ∧ schur T U V W y = 0 := by
  simpa using block_eq_iff T U V W x y 0 0

theorem block_kernel_lift (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B) (y : Y) :
    block T U V W (-(T.symm (U y)),y) =
      (0,schur T U V W y) := by
  simp [sub_eq_add_neg, add_comm]

/-- Apply the residual map without materializing a dense Schur matrix. -/
theorem residual_block (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B) (x : X) (y : Y) :
    (block T U V W (x,y)).2 -
        V (T.symm ((block T U V W (x,y)).1)) =
      schur T U V W y := by
  simp only [block_apply, map_add, T.symm_apply_apply, schur_apply]
  abel

theorem block_injective_iff (T : X ≃ₗ[K] A) (U : Y →ₗ[K] A)
    (V : X →ₗ[K] B) (W : Y →ₗ[K] B) :
    Function.Injective (block T U V W) ↔
      Function.Injective (schur T U V W) := by
  constructor
  · intro h y₁ y₂ hy
    have same : block T U V W (-(T.symm (U y₁)),y₁) =
        block T U V W (-(T.symm (U y₂)),y₂) := by
      rw [block_kernel_lift, block_kernel_lift, hy]
    exact congrArg Prod.snd (h same)
  · intro h z₁ z₂ hz
    obtain ⟨x₁,y₁⟩ := z₁
    obtain ⟨x₂,y₂⟩ := z₂
    have hy : y₁ = y₂ := by
      apply h
      rw [← residual_block T U V W x₁ y₁,
        ← residual_block T U V W x₂ y₂, hz]
    subst y₂
    have hx : x₁ = x₂ := by
      apply T.injective
      exact add_right_cancel (congrArg Prod.fst hz)
    exact Prod.ext hx rfl

end Semaev.CoefficientSchur

open scoped BigOperators
namespace Semaev.CoefficientBulkInverse

noncomputable def reciprocalPrefix {σ R : Type*} [CommRing R]
    (h : MvPowerSeries σ R) (L : ℕ) : MvPowerSeries σ R :=
  ∑ j ∈ Finset.range L, (-h)^j

theorem reciprocal_identity {σ R : Type*} [CommRing R]
    (h : MvPowerSeries σ R) (L : ℕ) :
    (1+h) * reciprocalPrefix h L = 1 - (-h)^L := by
  simpa [reciprocalPrefix, mul_comm, sub_neg_eq_add] using geom_sum_mul_neg (-h) L

/-- The finite reciprocal is exact on every coefficient of total degree below L. -/
theorem reciprocal_coeff {σ R : Type*} [CommRing R]
    (h : MvPowerSeries σ R) (hzero : h.constantCoeff = 0)
    (L : ℕ) (e : σ →₀ ℕ) (small : e.degree < L) :
    MvPowerSeries.coeff e ((1+h)*reciprocalPrefix h L) =
      MvPowerSeries.coeff e (1 : MvPowerSeries σ R) := by
  have hn : (-h).constantCoeff = 0 := by simp [hzero]
  have ho := MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (f := -h) L hn
  have hz : MvPowerSeries.coeff e ((-h)^L) = 0 := by
    apply MvPowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast small) ho
  rw [reciprocal_identity, map_sub, hz, sub_zero]

/-- Every monomial inside the rectangular box lies below the explicit cutoff. -/
theorem box_degree_lt {σ : Type*} [Fintype σ]
    (bounds : σ → ℕ) (e : σ →₀ ℕ)
    (inside : ∀ i, e i < bounds i) :
    e.degree < 1 + ∑ i, (bounds i - 1) := by
  classical
  rw [Finsupp.degree_eq_sum]
  have h : (∑ i, e i) ≤ ∑ i, (bounds i - 1) := by
    apply Finset.sum_le_sum
    intro i _
    have hi := inside i
    omega
  omega

/-- Explicit bulk reciprocal on an arbitrary multivariate rectangular box. -/
theorem reciprocal_on_box {σ R : Type*} [Fintype σ] [CommRing R]
    (h : MvPowerSeries σ R) (hzero : h.constantCoeff = 0)
    (bounds : σ → ℕ) (e : σ →₀ ℕ)
    (inside : ∀ i, e i < bounds i) :
    MvPowerSeries.coeff e
      ((1+h)*reciprocalPrefix h (1 + ∑ i, (bounds i - 1))) =
        MvPowerSeries.coeff e (1 : MvPowerSeries σ R) :=
  reciprocal_coeff h hzero _ e (box_degree_lt bounds e inside)

/-- Newton's reciprocal update squares the exact error. -/
theorem newton_error {R : Type*} [CommRing R] (f g : R) :
    1 - f * (g * (2-f*g)) = (1-f*g)^2 := by ring

def inputColumns (w d k b m : ℕ) : ℕ := (w+d)^k*(b+1)^m
def bulkColumns (w k b m : ℕ) : ℕ := w^k*(b+1)^m
def boundaryColumns (w d k b m : ℕ) : ℕ :=
  ((w+d)^k-w^k)*(b+1)^m
def outputRows (w d k b m : ℕ) : ℕ := w^k*(b+d+1)^m
def residualRows (w d k b m : ℕ) : ℕ :=
  w^k*((b+d+1)^m-(b+1)^m)

theorem column_split (w d k b m : ℕ) :
    bulkColumns w k b m + boundaryColumns w d k b m = inputColumns w d k b m := by
  unfold bulkColumns boundaryColumns inputColumns
  have hp : w^k ≤ (w+d)^k := Nat.pow_le_pow_left (by omega) _
  rw [← Nat.add_mul]
  congr 1
  omega

theorem row_split (w d k b m : ℕ) :
    bulkColumns w k b m + residualRows w d k b m = outputRows w d k b m := by
  unfold bulkColumns residualRows outputRows
  have hp : (b+1)^m ≤ (b+d+1)^m := Nat.pow_le_pow_left (by omega) _
  rw [← Nat.mul_add]
  congr 1
  omega

theorem one_axis_boundary (w d b : ℕ) :
    boundaryColumns w d 1 b 1 = d*(b+1) ∧
      residualRows w d 1 b 1 = w*d := by
  simp [boundaryColumns, residualRows,
    show b+d+1 = (b+1)+d by omega]

/-- The boundary fraction is bounded by the usual union/Bernoulli bound. -/
theorem boundary_fraction_upper (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    1 - x^k ≤ (k:ℝ)*(1-x) := by
  have h : 1 + (k:ℝ)*(x-1) ≤ x^k := by
    simpa using one_add_mul_le_pow (a := x-1) (by linarith) k
  nlinarith


noncomputable def newtonReciprocal {σ R : Type*} [CommRing R]
    (f : MvPowerSeries σ R) : ℕ → MvPowerSeries σ R
  | 0 => 1
  | n+1 => let g := newtonReciprocal f n; g * (2-f*g)

theorem newtonReciprocal_error {σ R : Type*} [CommRing R]
    (f : MvPowerSeries σ R) (n : ℕ) :
    1-f*newtonReciprocal f n = (1-f)^(2^n) := by
  induction n with
  | zero => simp [newtonReciprocal]
  | succ n ih =>
    rw [newtonReciprocal, newton_error, ih, ← pow_mul, pow_succ]

/-- After n Newton steps the reciprocal is exact below total degree 2^n. -/
theorem newtonReciprocal_coeff {σ R : Type*} [CommRing R]
    (h : MvPowerSeries σ R) (hzero : h.constantCoeff = 0)
    (n : ℕ) (e : σ →₀ ℕ) (small : e.degree < 2^n) :
    MvPowerSeries.coeff e ((1+h)*newtonReciprocal (1+h) n) =
      MvPowerSeries.coeff e (1 : MvPowerSeries σ R) := by
  have hn : (-h).constantCoeff = 0 := by simp [hzero]
  have ho := MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (f := -h) (2^n) hn
  have hz : MvPowerSeries.coeff e ((-h)^(2^n)) = 0 := by
    apply MvPowerSeries.coeff_of_lt_order
    exact lt_of_lt_of_le (by exact_mod_cast small) ho
  have herr := congrArg (MvPowerSeries.coeff e)
    (newtonReciprocal_error (1+h) n)
  have he : (1 : MvPowerSeries σ R) - (1+h) = -h := by abel
  rw [he, map_sub, hz] at herr
  exact (sub_eq_zero.mp herr).symm

theorem newtonReciprocal_on_box {σ R : Type*} [Fintype σ] [CommRing R]
    (h : MvPowerSeries σ R) (hzero : h.constantCoeff = 0)
    (bounds : σ → ℕ) (e : σ →₀ ℕ) (inside : ∀ i, e i < bounds i)
    (n : ℕ) (enough : 1 + ∑ i, (bounds i-1) ≤ 2^n) :
    MvPowerSeries.coeff e ((1+h)*newtonReciprocal (1+h) n) =
      MvPowerSeries.coeff e (1 : MvPowerSeries σ R) :=
  newtonReciprocal_coeff h hzero n e ((box_degree_lt bounds e inside).trans_le enough)


def fullGridBoundary (N d r : ℕ) : ℕ := N^r-(N-d)^r

theorem fullGrid_dimension_split (N d r : ℕ) :
    (N-d)^r + fullGridBoundary N d r = N^r := by
  unfold fullGridBoundary
  have hp : (N-d)^r ≤ N^r := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  omega

theorem fullGrid_two_axes (N d : ℕ) (hd : d ≤ N) :
    fullGridBoundary N d 2 = d*(2*N-d) := by
  unfold fullGridBoundary
  have hsub := Nat.sub_add_cancel hd
  have hp : (N-d)^2 ≤ N^2 := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  have hdim := Nat.sub_add_cancel hp
  have ht : d ≤ 2*N := by omega
  have htwo := Nat.sub_add_cancel ht
  nlinarith


/-- The explicit finite reciprocal applies directly to the reversed face. -/
theorem reversedFace_reciprocal_on_box {σ K : Type*} [Fintype σ] [CommRing K]
    (F : MvPolynomial σ K) (δ : σ →₀ ℕ) (corner : F.coeff δ = 1)
    (bounds : σ → ℕ) (e : σ →₀ ℕ) (inside : ∀ i, e i < bounds i) :
    MvPowerSeries.coeff e
      (Semaev.CoefficientBulkPivot.revF F δ *
        reciprocalPrefix (Semaev.CoefficientBulkPivot.revF F δ - 1)
          (1 + ∑ i, (bounds i-1))) =
      MvPowerSeries.coeff e (1 : MvPowerSeries σ K) := by
  have hz : (Semaev.CoefficientBulkPivot.revF F δ - 1).constantCoeff = 0 := by
    simp [corner]
  have h := reciprocal_on_box (Semaev.CoefficientBulkPivot.revF F δ - 1)
    hz bounds e inside
  rw [show 1 + (Semaev.CoefficientBulkPivot.revF F δ - 1) =
    Semaev.CoefficientBulkPivot.revF F δ by abel] at h
  exact h

end Semaev.CoefficientBulkInverse


namespace Semaev.CoefficientTargetInverse

/-- Adjugates glue to a uniform left inverse from an explicit Bezout certificate.
Over K[t], geometric full column rank at every finite target gives such a
certificate by the univariate gcd/Bezout argument. That existence argument
and its degree/complexity bounds are not formalized in this file. -/
theorem adjugate_bezout_left_inverse
    {R m n J : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype J]
    (A : Matrix m n R) (E : J → Matrix n m R) (c : J → R)
    (bezout : ∑ j, c j * (E j * A).det = 1) :
    (∑ j, c j • ((E j * A).adjugate * E j)) * A = 1 := by
  classical
  rw [Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, smul_smul]
  rw [← Finset.sum_smul, bezout, one_smul]

end Semaev.CoefficientTargetInverse
