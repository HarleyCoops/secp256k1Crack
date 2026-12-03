import Mathlib

/-!
Exact recovery from an automorphism-orbit collision. The eigenvalue is
public; no collision-finding algorithm or random-walk assumption is made.
For an order-q subgroup take K = ZMod q with its natural scalar action.
The checked recovery function verifies the actual collision before output.
-/

namespace SqDH.OrbitCollision

theorem collision_linear_relation
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (u v u' v' eigen : K)
    (collision : u • P + v • G = eigen • (u' • P + v' • G)) :
    (u - eigen * u') • P = (eigen * v' - v) • G := by
  apply sub_eq_zero.mp
  calc
    (u - eigen * u') • P - (eigen * v' - v) • G =
        (u • P + v • G) - eigen • (u' • P + v' • G) := by module
    _ = 0 := by rw [collision, sub_self]

theorem collision_scalar_point
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (u v u' v' eigen : K)
    (collision : u • P + v • G = eigen • (u' • P + v' • G))
    (denominator_ne : u - eigen * u' ≠ 0) :
    ((eigen * v' - v) / (u - eigen * u')) • G = P := by
  have relation := collision_linear_relation G P u v u' v' eigen collision
  have divided := congrArg (fun x : V => (u - eigen * u')⁻¹ • x) relation
  simp only [smul_smul, inv_mul_cancel₀ denominator_ne, one_smul] at divided
  simpa only [div_eq_mul_inv, mul_comm] using divided.symm

/-- Direct point output requires no separate faithfulness assumption. -/
theorem collision_square
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (a u v u' v' eigen : K) (input : P = a • G)
    (collision : u • P + v • G = eigen • (u' • P + v' • G))
    (denominator_ne : u - eigen * u' ≠ 0) :
    ((eigen * v' - v) / (u - eigen * u')) • P = (a ^ 2) • G := by
  have verified := collision_scalar_point G P u v u' v' eigen collision denominator_ne
  calc
    _ = ((eigen * v' - v) / (u - eigen * u')) • (a • G) := by rw [input]
    _ = a • (((eigen * v' - v) / (u - eigen * u')) • G) := by
      rw [smul_smul, smul_smul, mul_comm]
    _ = a • P := by rw [verified]
    _ = (a ^ 2) • G := by rw [input, smul_smul, pow_two]

theorem collision_scalar_eq
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (generator_ne : G ≠ 0)
    (a u v u' v' eigen : K) (input : P = a • G)
    (collision : u • P + v • G = eigen • (u' • P + v' • G))
    (denominator_ne : u - eigen * u' ≠ 0) :
    (eigen * v' - v) / (u - eigen * u') = a :=
  smul_left_injective K generator_ne
    ((collision_scalar_point G P u v u' v' eigen collision denominator_ne).trans input)

theorem degenerate_iff_scaled_pair
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (generator_ne : G ≠ 0) (u v u' v' eigen : K)
    (collision : u • P + v • G = eigen • (u' • P + v' • G)) :
    u - eigen * u' = 0 ↔ u = eigen * u' ∧ v = eigen * v' := by
  constructor
  · intro denominator_zero
    have relation := collision_linear_relation G P u v u' v' eigen collision
    rw [denominator_zero, zero_smul] at relation
    have numerator_zero : eigen * v' - v = 0 :=
      smul_left_injective K generator_ne (by simpa only [zero_smul] using relation.symm)
    exact ⟨sub_eq_zero.mp denominator_zero, (sub_eq_zero.mp numerator_zero).symm⟩
  · rintro ⟨first, _⟩
    exact sub_eq_zero.mpr first

theorem scaled_pair_collision_for_all_inputs
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G : V) (u v u' v' eigen : K)
    (first : u = eigen * u') (second : v = eigen * v') :
    ∀ P : V, u • P + v • G = eigen • (u' • P + v' • G) := by
  intro P
  rw [first, second]
  module

theorem six_orbit_injective
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (zeta : K) (primitive : IsPrimitiveRoot zeta 6) (P : V) (point_ne : P ≠ 0) :
    Function.Injective (fun i : Fin 6 => (zeta ^ (i : ℕ)) • P) := by
  intro i j equal
  apply Fin.ext
  exact primitive.pow_inj i.isLt j.isLt (smul_left_injective K point_ne equal)

theorem six_orbit_card
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq V]
    (zeta : K) (primitive : IsPrimitiveRoot zeta 6) (P : V) (point_ne : P ≠ 0) :
    (Finset.univ.image (fun i : Fin 6 => (zeta ^ (i : ℕ)) • P)).card = 6 := by
  rw [Finset.card_image_of_injective _ (six_orbit_injective zeta primitive P point_ne)]
  simp

theorem offset_collision_denominator_ne
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (generator_ne : G ≠ 0) (v v' eigen : K) (distinct : v ≠ v')
    (collision : P + v • G = eigen • (P + v' • G)) :
    (1 : K) - eigen ≠ 0 := by
  intro denominator_zero
  have eigen_one : eigen = 1 := (sub_eq_zero.mp denominator_zero).symm
  rw [eigen_one, one_smul] at collision
  exact distinct (smul_left_injective K generator_ne (add_left_cancel collision))

theorem offset_collision_square
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (G P : V) (generator_ne : G ≠ 0) (a v v' eigen : K)
    (input : P = a • G) (distinct : v ≠ v')
    (collision : P + v • G = eigen • (P + v' • G)) :
    ((eigen * v' - v) / (1 - eigen)) • P = (a ^ 2) • G := by
  have denominator_ne := offset_collision_denominator_ne
    G P generator_ne v v' eigen distinct collision
  simpa only [one_smul, mul_one] using
    collision_square G P a 1 v 1 v' eigen input
      (by simpa only [one_smul] using collision)
      (by simpa only [mul_one] using denominator_ne)

/-- A finite checked recovery function; it is not a collision finder. -/
def recoverChecked
    {K V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [DecidableEq V]
    (G P : V) (u v u' v' eigen : K) : Option V :=
  if u • P + v • G = eigen • (u' • P + v' • G) ∧ u - eigen * u' ≠ 0
  then some (((eigen * v' - v) / (u - eigen * u')) • P)
  else none

theorem recoverChecked_sound
    {K V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [DecidableEq V]
    (G P Q : V) (a u v u' v' eigen : K)
    (input : P = a • G)
    (returned : recoverChecked G P u v u' v' eigen = some Q) :
    Q = (a ^ 2) • G := by
  unfold recoverChecked at returned
  split_ifs at returned with checked
  · have eq := Option.some.inj returned
    exact eq.symm.trans (collision_square G P a u v u' v' eigen input checked.1 checked.2)

end SqDH.OrbitCollision

#print axioms SqDH.OrbitCollision.collision_square
#print axioms SqDH.OrbitCollision.degenerate_iff_scaled_pair
#print axioms SqDH.OrbitCollision.six_orbit_card
#print axioms SqDH.OrbitCollision.offset_collision_square
#print axioms SqDH.OrbitCollision.recoverChecked_sound
