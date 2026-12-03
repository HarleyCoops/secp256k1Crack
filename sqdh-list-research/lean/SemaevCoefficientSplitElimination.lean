import Mathlib

namespace Semaev.CoefficientSplitElimination

variable {R X Y Z : Type*} [CommRing R]
variable [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
variable [AddCommGroup Z] [Module R Z]

def fullMap (A : X →ₗ[R] Z) (C : Y →ₗ[R] Z) : X × Y →ₗ[R] Z :=
  A.comp (LinearMap.fst R X Y) + C.comp (LinearMap.snd R X Y)

def splitProject (A : X →ₗ[R] Z) (B : Z →ₗ[R] X) : Z →ₗ[R] Z :=
  LinearMap.id - A.comp B

def residual (A : X →ₗ[R] Z) (B : Z →ₗ[R] X) (C : Y →ₗ[R] Z) :
    Y →ₗ[R] Z := (splitProject A B).comp C

@[simp] theorem fullMap_apply (A : X →ₗ[R] Z) (C : Y →ₗ[R] Z)
    (x : X) (y : Y) :
    fullMap A C (x,y) = A x + C y := rfl

@[simp] theorem splitProject_apply (A : X →ₗ[R] Z) (B : Z →ₗ[R] X) (z : Z) :
    splitProject A B z = z - A (B z) := rfl

@[simp] theorem residual_apply (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (y : Y) :
    residual A B C y = C y - A (B (C y)) := rfl

theorem left_inverse_apply (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (split : B.comp A = LinearMap.id) (x : X) : B (A x) = x :=
  LinearMap.congr_fun split x

theorem splitProject_mem_ker (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (split : B.comp A = LinearMap.id) (z : Z) :
    splitProject A B z ∈ LinearMap.ker B := by
  change B (z - A (B z)) = 0
  rw [map_sub, left_inverse_apply A B split, sub_self]

theorem residual_mem_ker (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) (y : Y) :
    residual A B C y ∈ LinearMap.ker B :=
  splitProject_mem_ker A B split (C y)

/-- Every original solution is reconstructed from one residual solution. -/
theorem fullMap_eq_iff (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id)
    (x : X) (y : Y) (z : Z) :
    fullMap A C (x,y) = z ↔
      x = B z - B (C y) ∧ residual A B C y = splitProject A B z := by
  constructor
  · intro h
    have hx : x + B (C y) = B z := by
      have hb := congrArg B h
      simpa only [fullMap_apply, map_add, left_inverse_apply A B split] using hb
    refine ⟨eq_sub_iff_add_eq.mpr hx, ?_⟩
    rw [← h]
    simp only [fullMap_apply, splitProject_apply, residual_apply,
      map_add, left_inverse_apply A B split]
    abel
  · rintro ⟨hx, hy⟩
    rw [fullMap_apply, hx, map_sub]
    change C y - A (B (C y)) = z - A (B z) at hy
    calc
      (A (B z) - A (B (C y))) + C y =
          A (B z) + (C y - A (B (C y))) := by abel
      _ = A (B z) + (z - A (B z)) := by rw [hy]
      _ = z := by abel

theorem fullMap_zero_iff (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id)
    (x : X) (y : Y) :
    fullMap A C (x,y) = 0 ↔
      x = -B (C y) ∧ residual A B C y = 0 := by
  simpa using fullMap_eq_iff A B C split x y 0

/-- Kernel vectors lift by an explicit linear formula. -/
theorem fullMap_kernel_lift (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (y : Y) :
    fullMap A C (-B (C y),y) = residual A B C y := by
  simp [sub_eq_add_neg, add_comm]

theorem project_fullMap (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id)
    (x : X) (y : Y) :
    splitProject A B (fullMap A C (x,y)) = residual A B C y := by
  simp only [fullMap_apply, splitProject_apply, residual_apply,
    map_add, left_inverse_apply A B split]
  abel

theorem fullMap_injective_iff (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) :
    Function.Injective (fullMap A C) ↔ Function.Injective (residual A B C) := by
  constructor
  · intro h y₁ y₂ hy
    have hh : fullMap A C (-B (C y₁),y₁) =
        fullMap A C (-B (C y₂),y₂) := by
      rw [fullMap_kernel_lift, fullMap_kernel_lift, hy]
    exact congrArg Prod.snd (h hh)
  · intro h v₁ v₂ hv
    obtain ⟨x₁,y₁⟩ := v₁
    obtain ⟨x₂,y₂⟩ := v₂
    have hy : y₁ = y₂ := by
      apply h
      rw [← project_fullMap A B C split x₁ y₁,
        ← project_fullMap A B C split x₂ y₂, hv]
    subst y₂
    have hax : A x₁ = A x₂ := add_right_cancel hv
    have hx : x₁ = x₂ := by
      have hh := congrArg B hax
      simpa only [left_inverse_apply A B split] using hh
    exact Prod.ext hx rfl

/-- The residual output is the complete obstruction to solving any RHS. -/
theorem mem_range_fullMap_iff (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) (z : Z) :
    z ∈ LinearMap.range (fullMap A C) ↔
      splitProject A B z ∈ LinearMap.range (residual A B C) := by
  constructor
  · rintro ⟨⟨x,y⟩, h⟩
    exact ⟨y, ((fullMap_eq_iff A B C split x y z).mp h).2⟩
  · rintro ⟨y, hy⟩
    exact ⟨(B z - B (C y),y),
      (fullMap_eq_iff A B C split _ y z).mpr ⟨rfl,hy⟩⟩

/-- Projection to the boundary coordinate identifies the two kernels
linearly; the inverse reconstructs the eliminated coordinates explicitly. -/
def kernelEquiv (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) :
    LinearMap.ker (fullMap A C) ≃ₗ[R] LinearMap.ker (residual A B C) where
  toFun v := ⟨v.val.2, by
    change residual A B C v.val.2 = 0
    exact ((fullMap_zero_iff A B C split v.val.1 v.val.2).mp v.property).2⟩
  invFun y := ⟨(-B (C y.val),y.val), by
    change fullMap A C (-B (C y.val),y.val) = 0
    rw [fullMap_kernel_lift]
    exact y.property⟩
  left_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · exact (((fullMap_zero_iff A B C split v.val.1 v.val.2).mp v.property).1).symm
    · rfl
  right_inv y := Subtype.ext rfl
  map_add' v w := Subtype.ext rfl
  map_smul' r v := Subtype.ext rfl

/-- The split projection with its natural, smaller codomain. -/
def projectToKernel (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (split : B.comp A = LinearMap.id) : Z →ₗ[R] LinearMap.ker B :=
  (splitProject A B).codRestrict (LinearMap.ker B)
    (splitProject_mem_ker A B split)

def residualToKernel (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) :
    Y →ₗ[R] LinearMap.ker B :=
  (projectToKernel A B split).comp C

theorem projectToKernel_surjective (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (split : B.comp A = LinearMap.id) :
    Function.Surjective (projectToKernel A B split) := by
  intro z
  refine ⟨z.val, Subtype.ext ?_⟩
  change z.val - A (B z.val) = z.val
  rw [show B z.val = 0 from z.property, map_zero, sub_zero]

theorem mem_range_residualToKernel_iff (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) (z : LinearMap.ker B) :
    z ∈ LinearMap.range (residualToKernel A B C split) ↔
      z.val ∈ LinearMap.range (residual A B C) := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y,hy⟩
    exact ⟨y, Subtype.ext hy⟩

/-- Pass to the residual cokernel after discarding the split image of A. -/
def residualCokernelMap (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) :
    Z →ₗ[R] ((LinearMap.ker B) ⧸
      LinearMap.range (residualToKernel A B C split)) :=
  (LinearMap.range (residualToKernel A B C split)).mkQ.comp
    (projectToKernel A B split)

theorem ker_residualCokernelMap (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) :
    LinearMap.ker (residualCokernelMap A B C split) =
      LinearMap.range (fullMap A C) := by
  ext z
  change (LinearMap.range (residualToKernel A B C split)).mkQ
      (projectToKernel A B split z) = 0 ↔
    z ∈ LinearMap.range (fullMap A C)
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_range_residualToKernel_iff]
  exact (mem_range_fullMap_iff A B C split z).symm

theorem residualCokernelMap_surjective (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) :
    Function.Surjective (residualCokernelMap A B C split) :=
  (LinearMap.range (residualToKernel A B C split)).mkQ_surjective.comp
    (projectToKernel_surjective A B split)

/-- Exact cokernel preservation for rectangular split elimination. -/
noncomputable def cokernelEquiv (A : X →ₗ[R] Z) (B : Z →ₗ[R] X)
    (C : Y →ₗ[R] Z) (split : B.comp A = LinearMap.id) :
    (Z ⧸ LinearMap.range (fullMap A C)) ≃ₗ[R]
      ((LinearMap.ker B) ⧸ LinearMap.range (residualToKernel A B C split)) :=
  (Submodule.quotEquivOfEq _ _ (ker_residualCokernelMap A B C split).symm).trans
    ((residualCokernelMap A B C split).quotKerEquivOfSurjective
      (residualCokernelMap_surjective A B C split))

end Semaev.CoefficientSplitElimination
