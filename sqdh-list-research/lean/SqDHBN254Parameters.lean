import Mathlib

/-!
Kernel-checked arithmetic certificates for the Ethereum alt_bn128 parameters.

The named integers are taken from EIP-196/EIP-197 and the Arkworks BN254
configuration. Their names describe intended uses, not proved curve facts.
This file proves exact polynomial and modular identities, including order 12
of the residue of `fieldModulus` in the multiplicative monoid `ZMod scalarModulus`.
No primality, elliptic-curve group order, twist cofactor interpretation,
pairing construction, discrete-log algorithm, or attack cost is proved here.
All numeric certificates use `norm_num`; no native decision procedure is used.
-/

namespace SqDH.BN254Parameters

def seed : ℕ := 4965661367192848881

def fieldModulus : ℕ :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

def scalarModulus : ℕ :=
  21888242871839275222246405745257275088548364400416034343698204186575808495617

def twistCofactor : ℕ :=
  21888242871839275222246405745257275088844257914179612981679871602714643921549

theorem fieldModulus_quartic :
    fieldModulus = 36 * seed ^ 4 + 36 * seed ^ 3 + 24 * seed ^ 2 + 6 * seed + 1 := by
  norm_num [fieldModulus, seed]

theorem scalarModulus_quartic :
    scalarModulus = 36 * seed ^ 4 + 36 * seed ^ 3 + 18 * seed ^ 2 + 6 * seed + 1 := by
  norm_num [scalarModulus, seed]

theorem twistCofactor_quartic :
    twistCofactor = 36 * seed ^ 4 + 36 * seed ^ 3 + 30 * seed ^ 2 + 6 * seed + 1 := by
  norm_num [twistCofactor, seed]

theorem field_sub_scalar : fieldModulus - scalarModulus = 6 * seed ^ 2 := by
  norm_num [fieldModulus, scalarModulus, seed]

theorem modulus_size_bounds :
    2 ^ 253 ≤ fieldModulus ∧ fieldModulus < 2 ^ 254 ∧
    2 ^ 253 ≤ scalarModulus ∧ scalarModulus < 2 ^ 254 := by
  norm_num [fieldModulus, scalarModulus]

theorem power_one_mod_scalar :
    fieldModulus ^ 1 % scalarModulus = 147946756881789318990833708069417712966 := by
  norm_num [fieldModulus, scalarModulus]

theorem power_two_mod_scalar :
    fieldModulus ^ 2 % scalarModulus =
      21888242871839275217838484774961031246154997185409878258781734729429964517156 := by
  norm_num [fieldModulus, scalarModulus]

theorem power_three_mod_scalar :
    fieldModulus ^ 3 % scalarModulus =
      21888242871839275217838484774961031246007050428528088939761107053157389710902 := by
  norm_num [fieldModulus, scalarModulus]

theorem power_four_mod_scalar :
    fieldModulus ^ 4 % scalarModulus =
      21888242871839275217838484774961031246154997185409878258781734729429964517155 := by
  norm_num [fieldModulus, scalarModulus]

theorem power_six_mod_scalar :
    fieldModulus ^ 6 % scalarModulus =
      21888242871839275222246405745257275088548364400416034343698204186575808495616 := by
  norm_num [fieldModulus, scalarModulus]

theorem power_twelve_mod_scalar : fieldModulus ^ 12 % scalarModulus = 1 := by
  norm_num [fieldModulus, scalarModulus]

/-- Every positive proper divisor of 12 has a nonidentity residue. -/
theorem proper_divisor_powers_ne_one :
    fieldModulus ^ 1 % scalarModulus ≠ 1 ∧
    fieldModulus ^ 2 % scalarModulus ≠ 1 ∧
    fieldModulus ^ 3 % scalarModulus ≠ 1 ∧
    fieldModulus ^ 4 % scalarModulus ≠ 1 ∧
    fieldModulus ^ 6 % scalarModulus ≠ 1 := by
  rw [power_one_mod_scalar, power_two_mod_scalar, power_three_mod_scalar,
    power_four_mod_scalar, power_six_mod_scalar]
  norm_num

theorem power_twelve_mod_scalar_squared :
    fieldModulus ^ 12 % (scalarModulus ^ 2) =
      3473339211277834352237751710196306205901338321750952069986143438238697886911935302012434739736828654112206241167978301490944419789124965 := by
  norm_num [fieldModulus, scalarModulus]

theorem power_twelve_sub_one_mod_scalar_squared :
    (fieldModulus ^ 12 - 1) % (scalarModulus ^ 2) =
      3473339211277834352237751710196306205901338321750952069986143438238697886911935302012434739736828654112206241167978301490944419789124964 := by
  norm_num [fieldModulus, scalarModulus]

theorem scalar_squared_not_dvd :
    ¬scalarModulus ^ 2 ∣ fieldModulus ^ 12 - 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, power_twelve_sub_one_mod_scalar_squared]
  norm_num

/-- An exact factorization; the multiplier is odd. -/
theorem scalar_sub_one_two_adic_factorization :
    scalarModulus - 1 =
      2 ^ 28 * 81540058820840996586704275553141814055101440848469862132140264610111 ∧
    81540058820840996586704275553141814055101440848469862132140264610111 % 2 = 1 := by
  norm_num [scalarModulus]

theorem scalar_sub_one_two_adic_exact :
    2 ^ 28 ∣ scalarModulus - 1 ∧ ¬2 ^ 29 ∣ scalarModulus - 1 := by
  norm_num [scalarModulus]

/-- Relate the abstract residue-ring power to its certified natural remainder. -/
theorem residue_power_eq_one_iff (n : ℕ) :
    (fieldModulus : ZMod scalarModulus) ^ n = 1 ↔
      fieldModulus ^ n % scalarModulus = 1 := by
  have one_mod : 1 % scalarModulus = 1 := by norm_num [scalarModulus]
  simpa only [Nat.cast_pow, Nat.cast_one, one_mod] using
    (ZMod.natCast_eq_natCast_iff' (fieldModulus ^ n) 1 scalarModulus)

/-- Exact multiplicative order; this proof does not assume either integer prime. -/
theorem residue_order_twelve :
    orderOf (fieldModulus : ZMod scalarModulus) = 12 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · exact (residue_power_eq_one_iff 12).mpr power_twelve_mod_scalar
  · intro q hprime hdiv
    have hle : q ≤ 12 := Nat.le_of_dvd (by norm_num) hdiv
    have hq : q = 2 ∨ q = 3 := by
      interval_cases q <;> norm_num at *
    rcases hq with rfl | rfl
    · change (fieldModulus : ZMod scalarModulus) ^ 6 ≠ 1
      intro h
      exact proper_divisor_powers_ne_one.2.2.2.2
        ((residue_power_eq_one_iff 6).mp h)
    · change (fieldModulus : ZMod scalarModulus) ^ 4 ≠ 1
      intro h
      exact proper_divisor_powers_ne_one.2.2.2.1
        ((residue_power_eq_one_iff 4).mp h)

/-- The complete set of exponents giving remainder one is exactly the multiples of 12. -/
theorem power_mod_one_iff_twelve_dvd (n : ℕ) :
    fieldModulus ^ n % scalarModulus = 1 ↔ 12 ∣ n := by
  rw [← residue_power_eq_one_iff, ← orderOf_dvd_iff_pow_eq_one,
    residue_order_twelve]

end SqDH.BN254Parameters

#print axioms SqDH.BN254Parameters.fieldModulus_quartic
#print axioms SqDH.BN254Parameters.scalarModulus_quartic
#print axioms SqDH.BN254Parameters.twistCofactor_quartic
#print axioms SqDH.BN254Parameters.field_sub_scalar
#print axioms SqDH.BN254Parameters.modulus_size_bounds
#print axioms SqDH.BN254Parameters.power_one_mod_scalar
#print axioms SqDH.BN254Parameters.power_two_mod_scalar
#print axioms SqDH.BN254Parameters.power_three_mod_scalar
#print axioms SqDH.BN254Parameters.power_four_mod_scalar
#print axioms SqDH.BN254Parameters.power_six_mod_scalar
#print axioms SqDH.BN254Parameters.power_twelve_mod_scalar
#print axioms SqDH.BN254Parameters.proper_divisor_powers_ne_one
#print axioms SqDH.BN254Parameters.power_twelve_mod_scalar_squared
#print axioms SqDH.BN254Parameters.power_twelve_sub_one_mod_scalar_squared
#print axioms SqDH.BN254Parameters.scalar_squared_not_dvd
#print axioms SqDH.BN254Parameters.scalar_sub_one_two_adic_factorization
#print axioms SqDH.BN254Parameters.scalar_sub_one_two_adic_exact
#print axioms SqDH.BN254Parameters.residue_power_eq_one_iff
#print axioms SqDH.BN254Parameters.residue_order_twelve
#print axioms SqDH.BN254Parameters.power_mod_one_iff_twelve_dvd
