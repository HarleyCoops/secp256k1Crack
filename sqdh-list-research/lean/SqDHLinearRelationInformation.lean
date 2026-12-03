import Mathlib

/-!
Determination from linear-relation data only. This is not a running-time
lower bound for algorithms with access to the curve's native coordinates.
-/

namespace SqDH.LinearRelationInformation

variable {K V W : Type*} [Field K]
variable [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

theorem square_affine_line_constant_iff (a b : K) :
    (∀ t : K, (a + t * b) ^ 2 = a ^ 2) ↔ b = 0 := by
  constructor
  · intro h
    by_contra hb
    have e0 : a + (-a / b) * b = 0 := by
      rw [div_mul_cancel₀ _ hb]
      ring
    have e1 : a + ((1 - a) / b) * b = 1 := by
      rw [div_mul_cancel₀ _ hb]
      ring
    have h0 := h (-a / b)
    have h1 := h ((1 - a) / b)
    rw [e0, zero_pow (by decide)] at h0
    rw [e1, one_pow] at h1
    exact one_ne_zero (h1.trans h0.symm)
  · rintro rfl
    simp

theorem square_constant_on_fiber_iff
    (L : V →ₗ[K] W) (c : V →ₗ[K] K) (z₀ : V) (s : K) :
    (∀ z : V, L z = L z₀ → (c z - s) ^ 2 = (c z₀ - s) ^ 2) ↔
      LinearMap.ker L ≤ LinearMap.ker c := by
  constructor
  · intro h v hv
    change c v = 0
    apply (square_affine_line_constant_iff (c z₀ - s) (c v)).mp
    intro t
    have hL : L (z₀ + t • v) = L z₀ := by
      simp [LinearMap.mem_ker.mp hv]
    have hh := h (z₀ + t • v) hL
    simpa only [map_add, map_smul, smul_eq_mul, add_sub_right_comm] using hh
  · intro h z hz
    have hv : z - z₀ ∈ LinearMap.ker L := by
      simp [LinearMap.mem_ker, hz]
    have hc : c z = c z₀ := by
      have hh := LinearMap.mem_ker.mp (h hv)
      simpa only [map_sub, sub_eq_zero] using hh
    rw [hc]

theorem scalar_constant_on_fiber_iff
    (L : V →ₗ[K] W) (c : V →ₗ[K] K) (z₀ : V) :
    (∀ z : V, L z = L z₀ → c z = c z₀) ↔
      LinearMap.ker L ≤ LinearMap.ker c := by
  constructor
  · intro h v hv
    change c v = 0
    have hL : L (z₀ + v) = L z₀ := by
      simp [LinearMap.mem_ker.mp hv]
    have hh := h (z₀ + v) hL
    simpa only [map_add, add_eq_left] using hh
  · intro h z hz
    have hv : z - z₀ ∈ LinearMap.ker L := by
      simp [LinearMap.mem_ker, hz]
    have hh := LinearMap.mem_ker.mp (h hv)
    simpa only [map_sub, sub_eq_zero] using hh

theorem square_determined_iff_scalar_determined
    (L : V →ₗ[K] W) (c : V →ₗ[K] K) (z₀ : V) (s : K) :
    (∀ z : V, L z = L z₀ → (c z - s) ^ 2 = (c z₀ - s) ^ 2) ↔
      (∀ z : V, L z = L z₀ → c z = c z₀) :=
  (square_constant_on_fiber_iff L c z₀ s).trans
    (scalar_constant_on_fiber_iff L c z₀).symm

theorem square_value_determined_on_nonempty_fiber_iff
    (L : V →ₗ[K] W) (c : V →ₗ[K] K) (rhs : W) (s : K)
    (hne : ∃ z : V, L z = rhs) :
    (∃ d : K, ∀ z : V, L z = rhs → (c z - s) ^ 2 = d) ↔
      LinearMap.ker L ≤ LinearMap.ker c := by
  obtain ⟨z₀, hz₀⟩ := hne
  constructor
  · rintro ⟨d, hd⟩
    apply (square_constant_on_fiber_iff L c z₀ s).mp
    intro z hz
    exact (hd z (hz.trans hz₀)).trans (hd z₀ hz₀).symm
  · intro h
    refine ⟨(c z₀ - s) ^ 2, ?_⟩
    intro z hz
    exact (square_constant_on_fiber_iff L c z₀ s).mpr h z
      (hz.trans hz₀.symm)

theorem zero_and_one_readouts_on_fiber
    (L : V →ₗ[K] W) (c : V →ₗ[K] K) (z₀ v : V) (s : K)
    (hv : L v = 0) (hc : c v ≠ 0) :
    ∃ z w : V, L z = L z₀ ∧ L w = L z₀ ∧
      c z - s = 0 ∧ c w - s = 1 := by
  refine ⟨z₀ + (-(c z₀ - s) / c v) • v,
    z₀ + ((1 - (c z₀ - s)) / c v) • v, ?_, ?_, ?_, ?_⟩
  · simp [hv]
  · simp [hv]
  · simp only [map_add, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hc]
    ring
  · simp only [map_add, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ hc]
    ring

end SqDH.LinearRelationInformation

#print axioms SqDH.LinearRelationInformation.square_determined_iff_scalar_determined
#print axioms SqDH.LinearRelationInformation.square_value_determined_on_nonempty_fiber_iff
#print axioms SqDH.LinearRelationInformation.zero_and_one_readouts_on_fiber
