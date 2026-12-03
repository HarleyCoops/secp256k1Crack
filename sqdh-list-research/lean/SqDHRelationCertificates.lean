import Mathlib

/-!
Recover a target scalar and its squared point from verified point relations
and an ordinary transposed linear certificate. No factor logs are inputs.
Theorems establish correctness, not a running-time bound for finding the
certificate. The scalar verification theorem also protects moment readout.
-/

open scoped BigOperators

namespace SqDH.RelationCertificates

theorem transposed_certificate_scalar
    {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype I] [Fintype J]
    (A : I → J → K) (r : I → K) (c : J → K) (lam : I → K)
    (F : J → E) (G P : E) (shift : K)
    (rows : ∀ i, (∑ j, A i j • F j) = r i • G)
    (target : (∑ j, c j • F j) = P + shift • G)
    (certificate : ∀ j, (∑ i, lam i * A i j) = c j) :
    ((∑ i, lam i * r i) - shift) • G = P := by
  have combined : (∑ i, lam i * r i) • G = ∑ j, c j • F j := by
    calc
      (∑ i, lam i * r i) • G = ∑ i, (lam i * r i) • G := by
        rw [Finset.sum_smul]
      _ = ∑ i, lam i • (r i • G) := by simp only [mul_smul]
      _ = ∑ i, lam i • (∑ j, A i j • F j) := by simp only [rows]
      _ = ∑ i, ∑ j, (lam i * A i j) • F j := by
        simp only [Finset.smul_sum, mul_smul]
      _ = ∑ j, ∑ i, (lam i * A i j) • F j := Finset.sum_comm
      _ = ∑ j, (∑ i, lam i * A i j) • F j := by simp only [Finset.sum_smul]
      _ = ∑ j, c j • F j := by simp only [certificate]
  rw [sub_smul, combined, target]
  exact add_sub_cancel_right P (shift • G)

theorem verified_scalar_square
    {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (a d : K) (G P : E) (input : P = a • G) (verified : d • G = P) :
    d • P = (a ^ 2) • G := by
  calc
    d • P = d • (a • G) := by rw [input]
    _ = a • (d • G) := by rw [smul_smul, smul_smul, mul_comm d a]
    _ = a • P := by rw [verified]
    _ = (a ^ 2) • G := by rw [input, smul_smul, pow_two]

theorem transposed_certificate_square
    {K E I J : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Fintype I] [Fintype J]
    (A : I → J → K) (r : I → K) (c : J → K) (lam : I → K)
    (F : J → E) (G P : E) (shift a : K)
    (rows : ∀ i, (∑ j, A i j • F j) = r i • G)
    (target : (∑ j, c j • F j) = P + shift • G)
    (certificate : ∀ j, (∑ i, lam i * A i j) = c j)
    (input : P = a • G) :
    ((∑ i, lam i * r i) - shift) • P = (a ^ 2) • G :=
  verified_scalar_square a _ G P input
    (transposed_certificate_scalar A r c lam F G P shift rows target certificate)

end SqDH.RelationCertificates

#print axioms SqDH.RelationCertificates.transposed_certificate_scalar
#print axioms SqDH.RelationCertificates.verified_scalar_square
#print axioms SqDH.RelationCertificates.transposed_certificate_square
