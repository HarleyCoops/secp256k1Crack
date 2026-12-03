import Mathlib

/-!
# Uniform reconstruction for the cohomological coefficient test

The main theorem starts from a polynomial matrix A(t) over K whose specialized
column map is injective at every point of an algebraically closed extension L.
It constructs a polynomial left inverse over K itself. The Bezout certificate
is proved to exist; it is not an extra assumption of the main theorem.

If A has U columns and entry degrees at most d, the sparse theorem uses at
most U*d+1 selected maximal minors. The proof covers all geometric roots of
one initial minor by witness minors, then uses a gcd identity over K[t].
This bounds certificate support, not the cost of constructing the minors.

The specialization and transport statements allow reconstruction to be reused
at different targets and through valid grid-pairing coordinate changes. They
do not assert the pairing identity for an arbitrary grid construction.

Two compressed square systems cover every target when their determinant
polynomials are coprime. That theorem takes the coprimality certificate
explicitly; a randomized search for the compressions is not formalized.

For compact inverse factors, a checked certificate must give BOTH:
  F * product(factors) = diagonal(beta),
  beta_i divides det(F).
The second condition prevents an unverified claim about removable poles.
At every target where det(F) is nonzero, applying the factors to the diagonally
scaled right-hand side reconstructs the original vector exactly.

The polynomial-matrix algorithm and its complexity are external results:
Zhou, Labahn, Storjohann, "A deterministic algorithm for inverting a polynomial
matrix", equation (4), Theorem 8, and section 5.1:
https://cs.uwaterloo.ca/~glabahn/Papers/inverse.pdf
This file checks the algebraic certificates, not that algorithm's construction,
block-size/storage bounds, or a full index-calculus cost model.

Application still requires identifying the paper's actual coefficient matrix
and providing its geometric injectivity theorem. The restricted coefficient
test reconstructs multipliers; it does not distinguish targets with relations.
No faster ECDLP or SqDH algorithm is claimed.
-/

open scoped BigOperators
namespace Semaev.CoefficientUniformInverse

theorem bezout_of_no_common_geometric_root
    {K L J : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Fintype J] (p : J → Polynomial K)
    (noCommon : ∀ t : L, ∃ j, Polynomial.aeval t (p j) ≠ 0) :
    ∃ c : J → Polynomial K, ∑ j, c j * p j = 1 := by
  classical
  let g : Polynomial K := Finset.univ.gcd p
  have hdegree : g.degree = 0 := by
    by_contra hdegree
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective L
      (algebraMap K L).injective g hdegree
    obtain ⟨j, hj⟩ := noCommon t
    have hdiv : g ∣ p j := Finset.gcd_dvd (Finset.mem_univ j)
    obtain ⟨a, ha⟩ := hdiv
    apply hj
    rw [ha, map_mul, ht, zero_mul]
  have hunit : IsUnit g := Polynomial.isUnit_iff_degree_eq_zero.mpr hdegree
  obtain ⟨z, hz⟩ := hunit.exists_right_inv
  obtain ⟨b, hb⟩ := Finset.gcd_eq_sum_mul (Finset.univ : Finset J) p
  have hrepr : g = ∑ j, p j * b j := by simpa [g] using hb
  refine ⟨fun j => z * b j, ?_⟩
  calc
    ∑ j, (z * b j) * p j = z * ∑ j, p j * b j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = z * g := by rw [← hrepr]
    _ = 1 := by simpa only [mul_comm] using hz

/-- At most D+1 polynomials of degree at most D suffice to cover all targets. -/
theorem small_subfamily_no_common_root
    {K L J : Type*} [Field K] [Field L] [Algebra K L]
    (p : J → Polynomial K) (D : ℕ)
    (degreeBound : ∀ j, (p j).natDegree ≤ D)
    (noCommon : ∀ t : L, ∃ j, Polynomial.aeval t (p j) ≠ 0) :
    ∃ s : Finset J, s.card ≤ D+1 ∧
      ∀ t : L, ∃ j ∈ s, Polynomial.aeval t (p j) ≠ 0 := by
  classical
  choose witness hw using noCommon
  let j₀ : J := witness 0
  have hp₀ : p j₀ ≠ 0 := by
    intro hz
    have h := hw 0
    change Polynomial.aeval (0 : L) (p j₀) ≠ 0 at h
    apply h
    rw [hz, map_zero]
  let finiteRoots := (p j₀).rootSet_finite L
  let roots : Finset L := finiteRoots.toFinset
  have hcard : roots.card ≤ D := by
    have h := (p j₀).ncard_rootSet_le L
    rw [Set.ncard_eq_toFinset_card _ finiteRoots] at h
    exact h.trans (degreeBound j₀)
  refine ⟨insert j₀ (roots.image witness), ?_, ?_⟩
  · calc
      (insert j₀ (roots.image witness)).card ≤ (roots.image witness).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ roots.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ D+1 := Nat.add_le_add_right hcard 1
  · intro t
    by_cases ht : Polynomial.aeval t (p j₀) = 0
    · have hroot : t ∈ roots := by
        change t ∈ finiteRoots.toFinset
        apply finiteRoots.mem_toFinset.mpr
        exact (Polynomial.mem_rootSet_of_ne hp₀).mpr ht
      refine ⟨witness t, Finset.mem_insert_of_mem ?_, hw t⟩
      exact Finset.mem_image_of_mem witness hroot
    · exact ⟨j₀, Finset.mem_insert_self _ _, ht⟩

theorem sparse_bezout_of_no_common_geometric_root
    {K L J : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    (p : J → Polynomial K) (D : ℕ)
    (degreeBound : ∀ j, (p j).natDegree ≤ D)
    (noCommon : ∀ t : L, ∃ j, Polynomial.aeval t (p j) ≠ 0) :
    ∃ s : Finset J, s.card ≤ D+1 ∧
      ∃ c : s → Polynomial K, ∑ j : s, c j * p j = 1 := by
  classical
  obtain ⟨s, hs, hno⟩ := small_subfamily_no_common_root p D degreeBound noCommon
  refine ⟨s, hs, ?_⟩
  apply bezout_of_no_common_geometric_root (L := L) (fun j : s => p j)
  intro t
  obtain ⟨j, hj, hne⟩ := hno t
  exact ⟨⟨j, hj⟩, hne⟩

theorem det_rect_product_expansion
    {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n]
    (L : Matrix n m R) (A : Matrix m n R) :
    (L*A).det = ∑ e : n → m, (∏ i, L i (e i)) * (A.submatrix e id).det := by
  classical
  let D := (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap
  have hrow : L*A = (fun i => ∑ j : m, L i j • A j) := by
    ext i k
    simp [Matrix.mul_apply, Finset.sum_apply]
  change D (L*A) = _
  calc
    D (L*A) = D (fun i => ∑ j : m, L i j • A j) := congrArg D hrow
    _ = ∑ e : n → m, D (fun i => L i (e i) • A (e i)) :=
      D.map_sum (fun (i : n) (j : m) => L i j • A j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      exact D.map_smul_univ (fun i => L i (e i)) (fun i => A (e i))

theorem exists_matrix_left_inverse_of_injective
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (hA : Function.Injective A.mulVec) :
    ∃ B : Matrix n m K, B*A=1 := by
  classical
  obtain ⟨B,hB⟩ := A.mulVecLin.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨LinearMap.toMatrix' B, Matrix.ext_iff_mulVec.mpr ?_⟩
  intro v
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, Matrix.one_mulVec]
  exact LinearMap.congr_fun hB v

theorem exists_maximal_minor_of_injective
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (hA : Function.Injective A.mulVec) :
    ∃ e : n → m, (A.submatrix e id).det ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨B,hB⟩ := exists_matrix_left_inverse_of_injective A hA
  have hz : (B*A).det=0 := by
    rw [det_rect_product_expansion]
    simp [hn]
  rw [hB, Matrix.det_one] at hz
  exact one_ne_zero hz

theorem exists_mapped_maximal_minor_of_injective
    {R K m n : Type*} [CommRing R] [Field K]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (f : R →+* K)
    (hA : Function.Injective (A.map f).mulVec) :
    ∃ e : n → m, f (A.submatrix e id).det ≠ 0 := by
  obtain ⟨e,he⟩ := exists_maximal_minor_of_injective (A.map f) hA
  refine ⟨e, ?_⟩
  rwa [RingHom.map_det_submatrix]

theorem maximal_minors_no_common_geometric_root
    {K L m n : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial K))
    (hA : ∀ t : L, Function.Injective (A.map (Polynomial.aeval t)).mulVec) :
    ∀ t : L, ∃ e : n → m,
      Polynomial.aeval t (A.submatrix e id).det ≠ 0 := by
  intro t
  exact exists_mapped_maximal_minor_of_injective A
    (Polynomial.aeval t).toRingHom (hA t)

noncomputable def rowSelector
    {R m n : Type*} [CommRing R] (e : n → m) : Matrix n m R := by
  classical
  exact fun i j => if e i = j then 1 else 0

theorem rowSelector_mul
    {R m n : Type*} [CommRing R] [Fintype m]
    (e : n → m) (A : Matrix m n R) :
    rowSelector e * A = A.submatrix e id := by
  classical
  ext i j
  change (∑ k : m, (if e i = k then (1 : R) else 0) * A k j) = A (e i) j
  simp

/-- Same determinant expansion argument as SemaevRepeatedTargetCoefficient.lean. -/
theorem determinant_target_degree
    {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix n n (Polynomial K)) (d : ℕ)
    (small : ∀ i j, (A i j).natDegree ≤ d) :
    A.det.natDegree ≤ Fintype.card n * d := by
  classical
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  calc
    _ = (∏ i : n, A (σ i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]
      · rw [h, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
    _ ≤ ∑ i : n, (A (σ i) i).natDegree :=
      Polynomial.natDegree_prod_le Finset.univ _
    _ ≤ ∑ i : n, d := Finset.sum_le_sum fun i _ => small (σ i) i
    _ = _ := by simp

theorem maximal_minor_target_degree
    {K m n : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial K)) (d : ℕ)
    (small : ∀ i j, (A i j).natDegree ≤ d) (rows : n → m) :
    (A.submatrix rows id).det.natDegree ≤ Fintype.card n * d := by
  apply determinant_target_degree _ d
  intro i j
  exact small (rows i) j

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

/-- Geometric injectivity gives a polynomial left inverse over the original field. -/
theorem polynomial_left_inverse_of_geometric_injective
    {K L m n : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial K))
    (hA : ∀ t : L, Function.Injective (A.map (Polynomial.aeval t)).mulVec) :
    ∃ B : Matrix n m (Polynomial K), B*A=1 := by
  classical
  obtain ⟨c,hc⟩ := bezout_of_no_common_geometric_root (L := L)
    (fun e : n → m => (A.submatrix e id).det)
    (maximal_minors_no_common_geometric_root A hA)
  refine ⟨∑ e : n → m, c e •
    ((rowSelector (R := Polynomial K) e * A).adjugate * rowSelector (R := Polynomial K) e), ?_⟩
  exact adjugate_bezout_left_inverse A
    (fun e : n → m => rowSelector (R := Polynomial K) e) c
    (by
      calc
        _ = ∑ j, c j * (A.submatrix _ id).det := by
          apply Finset.sum_congr rfl
          intro j _
          exact congrArg (fun z => c j * Matrix.det z) (rowSelector_mul _ A)
        _ = 1 := hc)

/-- Only U*d+1 selected minors are needed; their Bezout coefficients are in K[t]. -/
theorem sparse_polynomial_left_inverse
    {K L m n : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial K)) (d : ℕ)
    (small : ∀ i j, (A i j).natDegree ≤ d)
    (hA : ∀ t : L, Function.Injective (A.map (Polynomial.aeval t)).mulVec) :
    ∃ s : Finset (n → m), s.card ≤ Fintype.card n * d + 1 ∧
      ∃ c : s → Polynomial K,
        (∑ e : s, c e •
          ((rowSelector (R := Polynomial K) (e : n → m)*A).adjugate * rowSelector (R := Polynomial K) (e : n → m)) : Matrix n m (Polynomial K)) * A = (1 : Matrix n n (Polynomial K)) := by
  classical
  obtain ⟨s,hs,c,hc⟩ := sparse_bezout_of_no_common_geometric_root (L := L)
    (fun e : n → m => (A.submatrix e id).det) (Fintype.card n * d)
    (maximal_minor_target_degree A d small)
    (maximal_minors_no_common_geometric_root A hA)
  refine ⟨s,hs,c,?_⟩
  exact adjugate_bezout_left_inverse A
    (fun e : s => rowSelector (R := Polynomial K) (e : n → m)) c
    (by
      calc
        _ = ∑ j, c j * (A.submatrix _ id).det := by
          apply Finset.sum_congr rfl
          intro j _
          exact congrArg (fun z => c j * Matrix.det z) (rowSelector_mul _ A)
        _ = 1 := hc)

theorem matrix_left_inverse_specializes
    {K L m n : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial K)) (B : Matrix n m (Polynomial K))
    (hleft : B*A=1) (t : L) :
    B.map (Polynomial.aeval t) * A.map (Polynomial.aeval t) = 1 := by
  change B.map (Polynomial.aeval t).toRingHom *
    A.map (Polynomial.aeval t).toRingHom = 1
  rw [← Matrix.map_mul (f := (Polynomial.aeval t).toRingHom), hleft]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem specialized_reconstruction
    {K L m n : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial K)) (B : Matrix n m (Polynomial K))
    (hleft : B*A=1) (t : L) (x : n → L) :
    (B.map (Polynomial.aeval t)).mulVec
      ((A.map (Polynomial.aeval t)).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, matrix_left_inverse_specializes A B hleft t,
    Matrix.one_mulVec]

section Transport
variable {K X Y U V : Type*} [Field K]
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

/-- Reuse one canonical reconstruction operator through any valid grid pairings. -/
theorem reconstruction_via_transport
    (Jin : X ≃ₗ[K] U) (Jout : Y ≃ₗ[K] V)
    (phi : X →ₗ[K] Y) (A : U →ₗ[K] V) (B : V →ₗ[K] U)
    (transport : Jout.toLinearMap.comp phi = A.comp Jin.toLinearMap)
    (left : B.comp A = LinearMap.id)
    (x : X) :
    Jin.symm (B (Jout (phi x))) = x := by
  have ht := LinearMap.congr_fun transport x
  have hl := LinearMap.congr_fun left (Jin x)
  change Jout (phi x) = A (Jin x) at ht
  change B (A (Jin x)) = Jin x at hl
  rw [ht, hl, Jin.symm_apply_apply]

end Transport
/-- Two compressed square systems suffice once their determinants are coprime. -/
theorem two_compressions_left_inverse
    {R m n : Type*} [CommRing R] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (E₀ E₁ : Matrix n m R)
    (coprime : IsCoprime (E₀*A).det (E₁*A).det) :
    ∃ B : Matrix n m R, B*A=1 := by
  obtain ⟨a,b,h⟩ := coprime
  refine ⟨a • ((E₀*A).adjugate * E₀) +
    b • ((E₁*A).adjugate * E₁), ?_⟩
  rw [Matrix.add_mul]
  simp_rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.adjugate_mul, smul_smul]
  rw [← add_smul, h, one_smul]

theorem two_compressions_cover_targets
    {K L m n : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial K)) (E₀ E₁ : Matrix n m (Polynomial K))
    (coprime : IsCoprime (E₀*A).det (E₁*A).det) (t : L) :
    Polynomial.aeval t (E₀*A).det ≠ 0 ∨
      Polynomial.aeval t (E₁*A).det ≠ 0 := by
  obtain ⟨a,b,h⟩ := coprime
  by_contra hn
  push Not at hn
  have he := congrArg (Polynomial.aeval t) h
  simp only [map_add, map_mul, map_one, hn.1, hn.2, mul_zero, add_zero] at he
  exact zero_ne_one he

/-- Over an algebraically closed extension, geometric injectivity is equivalent
to one polynomial left inverse defined over the original coefficient field. -/
theorem polynomial_left_inverse_iff_geometric_injective
    {K L m n : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n (Polynomial K)) :
    (∃ B : Matrix n m (Polynomial K), B*A=1) ↔
      ∀ t : L, Function.Injective (A.map (Polynomial.aeval t)).mulVec := by
  constructor
  · rintro ⟨B,hB⟩ t
    exact (show Function.LeftInverse (B.map (Polynomial.aeval t)).mulVec
      (A.map (Polynomial.aeval t)).mulVec from
        fun x => specialized_reconstruction A B hB t x).injective
  · exact polynomial_left_inverse_of_geometric_injective A

end Semaev.CoefficientUniformInverse

namespace Semaev.CoefficientFactorInverse
open scoped Matrix

theorem divisor_image_ne_zero
    {R L : Type*} [CommRing R] [Field L]
    (f : R →+* L) {a b : R} (divides : a ∣ b) (hb : f b ≠ 0) :
    f a ≠ 0 := by
  obtain ⟨c,hc⟩ := divides
  intro ha
  apply hb
  rw [hc, map_mul, ha, zero_mul]

theorem map_factor_certificate
    {R L n : Type*} [CommRing R] [Field L] [Fintype n] [DecidableEq n]
    (f : R →+* L) (F : Matrix n n R)
    (factors : List (Matrix n n R)) (beta : n → R)
    (certificate : F*factors.prod = Matrix.diagonal beta) :
    F.map f * (factors.map (fun M => M.map f)).prod =
      Matrix.diagonal (fun i => f (beta i)) := by
  have hp : factors.prod.map f = (factors.map (fun M => M.map f)).prod := by
    change f.mapMatrix factors.prod = _
    rw [map_list_prod]
    rfl
  have hm := congrArg (fun M : Matrix n n R => M.map f) certificate
  rw [Matrix.map_mul, hp, Matrix.diagonal_map (map_zero f)] at hm
  exact hm

/-- Certified denominators suffice for a left inverse on each regular target. -/
theorem factorized_left_inverse
    {R L n : Type*} [CommRing R] [Field L] [Fintype n] [DecidableEq n]
    (f : R →+* L) (F : Matrix n n R)
    (factors : List (Matrix n n R)) (beta : n → R)
    (certificate : F*factors.prod = Matrix.diagonal beta)
    (divides : ∀ i, beta i ∣ F.det) (regular : f F.det ≠ 0) :
    ((factors.map (fun M => M.map f)).prod *
      Matrix.diagonal (fun i => (f (beta i))⁻¹)) * F.map f = 1 := by
  have hb : ∀ i, f (beta i) ≠ 0 :=
    fun i => divisor_image_ne_zero f (divides i) regular
  have hm := map_factor_certificate f F factors beta certificate
  have rightInverse :
      F.map f * ((factors.map (fun M => M.map f)).prod *
        Matrix.diagonal (fun i => (f (beta i))⁻¹)) = 1 := by
    rw [← Matrix.mul_assoc, hm, Matrix.diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hb _), Matrix.diagonal_one]
  exact mul_eq_one_comm.mp rightInverse

theorem foldr_mulVec_eq_product
    {L n : Type*} [Field L] [Fintype n] [DecidableEq n]
    (factors : List (Matrix n n L)) (v : n → L) :
    factors.foldr (fun M w => M *ᵥ w) v = factors.prod *ᵥ v := by
  induction factors with
  | nil => simp
  | cons M factors ih =>
      simp only [List.foldr_cons, List.prod_cons, ih, Matrix.mulVec_mulVec]

/-- Apply the factors separately; the evaluator never forms their product. -/
theorem factorized_reconstruction
    {R L n : Type*} [CommRing R] [Field L] [Fintype n] [DecidableEq n]
    (f : R →+* L) (F : Matrix n n R)
    (factors : List (Matrix n n R)) (beta : n → R)
    (certificate : F*factors.prod = Matrix.diagonal beta)
    (divides : ∀ i, beta i ∣ F.det) (regular : f F.det ≠ 0)
    (x : n → L) :
    (factors.map (fun M => M.map f)).foldr (fun M w => M *ᵥ w)
      (fun i => (f (beta i))⁻¹ * (F.map f *ᵥ x) i) = x := by
  rw [foldr_mulVec_eq_product]
  have hdiag :
      (fun i => (f (beta i))⁻¹ * (F.map f *ᵥ x) i) =
        Matrix.diagonal (fun i => (f (beta i))⁻¹) *ᵥ (F.map f *ᵥ x) := by
    funext i
    exact (Matrix.mulVec_diagonal
      (fun j => (f (beta j))⁻¹) (F.map f *ᵥ x) i).symm
  rw [hdiag, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    factorized_left_inverse f F factors beta certificate divides regular,
    Matrix.one_mulVec]

theorem factorized_reconstruction_of_solution
    {R L n : Type*} [CommRing R] [Field L] [Fintype n] [DecidableEq n]
    (f : R →+* L) (F : Matrix n n R)
    (factors : List (Matrix n n R)) (beta : n → R)
    (certificate : F*factors.prod = Matrix.diagonal beta)
    (divides : ∀ i, beta i ∣ F.det) (regular : f F.det ≠ 0)
    (x y : n → L) (solution : F.map f *ᵥ x = y) :
    (factors.map (fun M => M.map f)).foldr (fun M w => M *ᵥ w)
      (fun i => (f (beta i))⁻¹ * y i) = x := by
  rw [← solution]
  exact factorized_reconstruction f F factors beta certificate divides regular x

theorem polynomial_factorized_reconstruction
    {K L n : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype n] [DecidableEq n]
    (F : Matrix n n (Polynomial K))
    (factors : List (Matrix n n (Polynomial K))) (beta : n → Polynomial K)
    (certificate : F*factors.prod = Matrix.diagonal beta)
    (divides : ∀ i, beta i ∣ F.det)
    (t : L) (regular : Polynomial.aeval t F.det ≠ 0) (x : n → L) :
    (∀ i, Polynomial.aeval t (beta i) ≠ 0) ∧
      (factors.map (fun M => M.map (Polynomial.aeval t))).foldr
        (fun M w => M *ᵥ w)
        (fun i => (Polynomial.aeval t (beta i))⁻¹ *
          (F.map (Polynomial.aeval t) *ᵥ x) i) = x := by
  refine ⟨fun i => divisor_image_ne_zero
    (Polynomial.aeval t).toRingHom (divides i) regular, ?_⟩
  exact factorized_reconstruction (Polynomial.aeval t).toRingHom F factors beta
    certificate divides regular x

/-- A square chart recovers the solution of the original rectangular system. -/
theorem compressed_factorized_reconstruction
    {R L m n : Type*} [CommRing R] [Field L]
    [Fintype m] [Fintype n] [DecidableEq n]
    (f : R →+* L) (A : Matrix m n R) (E : Matrix n m R)
    (factors : List (Matrix n n R)) (beta : n → R)
    (certificate : (E*A)*factors.prod = Matrix.diagonal beta)
    (divides : ∀ i, beta i ∣ (E*A).det) (regular : f (E*A).det ≠ 0)
    (x : n → L) (y : m → L) (solution : A.map f *ᵥ x = y) :
    (factors.map (fun M => M.map f)).foldr (fun M w => M *ᵥ w)
      (fun i => (f (beta i))⁻¹ * (E.map f *ᵥ y) i) = x := by
  apply factorized_reconstruction_of_solution f (E*A) factors beta
    certificate divides regular x (E.map f *ᵥ y)
  rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, solution]

end Semaev.CoefficientFactorInverse
