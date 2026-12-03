#!/usr/bin/env python3
"""Full secp256k1 benchmark recovery through a sealed SqDH oracle.

This is a correctness-first implementation of the Maurer--Wolf reduction on
the paper's explicit smooth Montgomery/Jacobi-quartic auxiliary curve.  It
uses independent prime-power projections, two-dimensional handling of the
shared 2 and 149 components, BSGS, and CRT.  It does not implement the paper's
unpublished addition chains or claim its 5,951-query operating point.

Only oracle handles are used for secret-dependent field elements.  Public
Montgomery arithmetic is used for bases, baby steps, and final verification.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Optional

try:
    from .cheon_recovery import crt, secp256k1_public
    from .sealed_sqdh_oracle import (
        INV2_MOD_N,
        N_ORDER as N,
        OracleHandle,
        create_sealed_sqdh_oracle,
        sqdh_polarized_mul,
    )
except ImportError:  # Direct execution from this directory.
    from cheon_recovery import crt, secp256k1_public
    from sealed_sqdh_oracle import (
        INV2_MOD_N,
        N_ORDER as N,
        OracleHandle,
        create_sealed_sqdh_oracle,
        sqdh_polarized_mul,
    )


D2 = 2384
D1 = int("48570507230417867207873735322436202958119587078444147070607903198906071536")
M = D1 * D2
A_M = int("88638144682573241996153457438828024471045690715095677523797807825160883137351")
A_J = int("109342274534023592202028039522451939802931332059077205653446175762568611598430")
ALPHA_J = int("21478734262965202010711512343689258325033088625858038491944899329283878589532")
GAMMA_J = int("65056656953168532212630267699565012329459384792286812474315977197582929437242")

G1_M = (
    int("33254136698580769117093929145052120065796182365564894892002236601515117695859"),
    int("46528687260467637000630865378781956159205511452557172699429159106326329490251"),
)
G2_M = (
    int("89938070433149222729193204539095060158268665174098918161595360836684198146428"),
    int("40909313475217420197501845992448055927955479718955249734152110883227611452786"),
)

D1_FACTORIZATION = (
    (2, 4),
    (13, 1),
    (41, 1),
    (149, 1),
    (4943, 1),
    (569887, 1),
    (6985409, 1),
    (7530239, 1),
    (11636699, 1),
    (14868929, 1),
    (2592784379, 1),
    (17149149799, 1),
    (33530554423, 1),
)
D2_FACTORIZATION = {2: 4, 149: 1}

MontgomeryPoint = Optional[tuple[int, int]]


@dataclass(frozen=True)
class JPublic:
    """Public extended Jacobi point; all coordinates are integers modulo n."""

    X: int
    Y: int
    Z: int
    U: int
    V: int
    W: int
    T: int


@dataclass(frozen=True)
class JImplicit:
    """Secret-dependent extended Jacobi point made only of oracle handles."""

    X: OracleHandle
    Y: OracleHandle
    Z: OracleHandle
    U: OracleHandle
    V: OracleHandle
    W: OracleHandle
    T: OracleHandle


J_PUBLIC_IDENTITY = JPublic(0, 1, 1, 0, 0, 1, 1)


def mont_on_curve(point: MontgomeryPoint) -> bool:
    if point is None:
        return True
    u, v = point
    return (v * v - (u * u * u + A_M * u * u + u)) % N == 0


def mont_neg(point: MontgomeryPoint) -> MontgomeryPoint:
    if point is None:
        return None
    return point[0], (-point[1]) % N


def mont_add(first: MontgomeryPoint, second: MontgomeryPoint) -> MontgomeryPoint:
    """Complete affine Montgomery addition with explicit exceptional cases."""
    if first is None:
        return second
    if second is None:
        return first
    u1, v1 = first
    u2, v2 = second
    if u1 == u2:
        if (v1 + v2) % N == 0:
            return None
        slope = (3 * u1 * u1 + 2 * A_M * u1 + 1) * pow(2 * v1, -1, N) % N
    else:
        slope = (v2 - v1) * pow((u2 - u1) % N, -1, N) % N
    u3 = (slope * slope - A_M - u1 - u2) % N
    v3 = (slope * (u1 - u3) - v1) % N
    return u3, v3


def mont_mul(scalar: int, point: MontgomeryPoint) -> MontgomeryPoint:
    scalar = int(scalar)
    if scalar < 0:
        return mont_mul(-scalar, mont_neg(point))
    result: MontgomeryPoint = None
    addend = point
    while scalar:
        if scalar & 1:
            result = mont_add(result, addend)
        addend = mont_add(addend, addend)
        scalar >>= 1
    return result


def mont_to_jpublic(point: MontgomeryPoint) -> JPublic:
    """The paper's zero-inversion projective Montgomery-to-Jacobi map."""
    if point is None:
        return J_PUBLIC_IDENTITY
    u, v = point
    u2 = u * u % N
    v2 = v * v % N
    t = (ALPHA_J * u - A_J) % N
    Z = (ALPHA_J * ALPHA_J * u2 - 2 * ALPHA_J * A_J * u + A_J * A_J - 1) % N
    if v == 0 and Z == 0:
        # Continuous limit at the two exceptional Montgomery 2-torsion points:
        # Y/X^2 tends to t=alpha*u-a=±1 on the Jacobi points at infinity.
        return JPublic(1, t, 0, 1, 0, 0, 1)
    X = GAMMA_J * v % N
    U = GAMMA_J * GAMMA_J * v2 % N
    W = Z * Z % N
    Y = (t * U - W) % N
    V = 2 * X * Z % N
    return JPublic(X, Y, Z, U, V, W, (U + W) % N)


def jpublic_affine(point: JPublic) -> tuple[int, int]:
    if point.Z % N == 0:
        raise ValueError("Jacobi point has no affine x coordinate")
    return point.X * pow(point.Z, -1, N) % N, point.Y * pow(point.W, -1, N) % N


def jpublic_valid(point: JPublic) -> bool:
    values = (point.X, point.Y, point.Z, point.U, point.V, point.W, point.T)
    if any(value % N != value for value in values):
        return False
    return (
        point.U == point.X * point.X % N
        and point.V == 2 * point.X * point.Z % N
        and point.W == point.Z * point.Z % N
        and point.T == (point.U + point.W) % N
        and point.Y * point.Y % N
        == (point.U * point.U + 2 * A_J * point.U * point.W + point.W * point.W) % N
    )


class ImplicitField:
    """SqDH-only field arithmetic over opaque secp256k1 point handles."""

    def __init__(self, oracle):
        self.oracle = oracle
        self.generator = oracle.generator()
        self.zero = self.public(0)
        self.one = self.public(1)

    def public(self, value: int) -> OracleHandle:
        return self.oracle.scale_public(value % N, self.generator)

    def add(self, first: OracleHandle, second: OracleHandle) -> OracleHandle:
        return self.oracle.add(first, second)

    def sub(self, first: OracleHandle, second: OracleHandle) -> OracleHandle:
        return self.oracle.sub(first, second)

    def scale(self, value: int, handle: OracleHandle) -> OracleHandle:
        return self.oracle.scale_public(value % N, handle)

    def square(self, handle: OracleHandle) -> OracleHandle:
        return self.oracle.sqdh(handle)

    def mul(self, first: OracleHandle, second: OracleHandle) -> OracleHandle:
        return sqdh_polarized_mul(self.oracle, first, second)

    def power(self, base: OracleHandle, exponent: int) -> OracleHandle:
        if exponent < 0:
            raise ValueError("negative implicit exponent")
        if exponent == 0:
            return self.one
        bits = bin(exponent)[2:]
        result = base
        for bit in bits[1:]:
            result = self.square(result)
            if bit == "1":
                result = self.mul(result, base)
        return result

    def is_zero(self, handle: OracleHandle) -> bool:
        return self.oracle.reveal_affine(handle) is None

    def equals_public(self, handle: OracleHandle, value: int) -> bool:
        return self.is_zero(self.sub(handle, self.public(value)))


def jimplicit_from_public(field: ImplicitField, point: JPublic) -> JImplicit:
    return JImplicit(*(field.public(value) for value in (
        point.X, point.Y, point.Z, point.U, point.V, point.W, point.T
    )))


def jimplicit_neg(field: ImplicitField, point: JImplicit) -> JImplicit:
    return JImplicit(
        field.scale(-1, point.X), point.Y, point.Z, point.U,
        field.scale(-1, point.V), point.W, point.T,
    )


def jimplicit_double(field: ImplicitField, point: JImplicit) -> JImplicit:
    """Paper 8-SqDH doubling, plus one square to maintain V=2XZ."""
    B = field.square(point.Y)
    B2 = field.square(B)
    UU = field.square(point.U)
    WW = field.square(point.W)
    Z3 = field.sub(WW, UU)
    W3 = field.square(Z3)
    xz = field.sub(field.sub(field.square(field.add(point.X, point.Z)), point.U), point.W)
    t2 = field.scale(2 * pow(A_J, -1, N), field.sub(field.sub(B, UU), WW))
    X3 = field.scale(INV2_MOD_N, field.sub(field.sub(field.square(field.add(xz, point.Y)), t2), B))
    U3 = field.square(X3)
    Y3 = field.sub(field.sub(field.scale(2, B2), field.scale(A_J, U3)), W3)
    T3 = field.add(U3, W3)
    V3 = field.sub(field.square(field.add(X3, Z3)), T3)
    return JImplicit(X3, Y3, Z3, U3, V3, W3, T3)


def jimplicit_add(field: ImplicitField, first: JImplicit, second: JImplicit) -> JImplicit:
    """Bernstein--Lange strongly unified addition (8M+3S, here 19 SqDH)."""
    E1 = field.add(first.V, first.Y)
    E2 = field.add(second.V, second.Y)
    UU = field.mul(first.U, second.U)
    VV = field.mul(first.V, second.V)
    WW = field.mul(first.W, second.W)
    YY = field.mul(first.Y, second.Y)
    F = field.add(WW, UU)
    G = field.scale(2, VV)
    X3 = field.sub(field.sub(field.mul(E1, E2), VV), YY)
    TT = field.mul(first.T, second.T)
    Y3 = field.add(
        field.mul(F, field.add(field.scale(4, YY), field.scale(A_J, G))),
        field.mul(field.sub(TT, F), G),
    )
    Z3 = field.scale(2, field.sub(WW, UU))
    U3 = field.square(X3)
    W3 = field.square(Z3)
    T3 = field.add(U3, W3)
    V3 = field.sub(field.square(field.add(X3, Z3)), T3)
    return JImplicit(X3, Y3, Z3, U3, V3, W3, T3)


def jimplicit_scalar(field: ImplicitField, scalar: int, point: JImplicit) -> JImplicit:
    """Implicit Jacobi scalar multiplication using the verified group formulas."""
    if scalar < 0:
        return jimplicit_scalar(field, -scalar, jimplicit_neg(field, point))
    result = jimplicit_from_public(field, J_PUBLIC_IDENTITY)
    for bit in bin(scalar)[2:]:
        result = jimplicit_double(field, result)
        if bit == "1":
            result = jimplicit_add(field, result, point)
    return result


def jimplicit_equals_public(field: ImplicitField, point: JImplicit, public: JPublic) -> bool:
    """Projective equality without inversion or SqDH queries."""
    x_difference = field.sub(field.scale(public.Z, point.X), field.scale(public.X, point.Z))
    if not field.is_zero(x_difference):
        return False
    y_difference = field.sub(field.scale(public.W, point.Y), field.scale(public.Y, point.W))
    return field.is_zero(y_difference)


def implicit_tonelli_shanks(field: ImplicitField, value: OracleHandle) -> Optional[OracleHandle]:
    """Return an implicit square root, or None after an algebraic QR failure."""
    if field.is_zero(value):
        return field.zero
    q = (N - 1) // 64
    root = field.power(value, (q + 1) // 2)
    t = field.power(value, q)
    m = 6
    nonresidue = 2
    while pow(nonresidue, (N - 1) // 2, N) != N - 1:
        nonresidue += 1
    c = pow(nonresidue, q, N)
    while not field.equals_public(t, 1):
        least = None
        t_power = t
        for i in range(1, m):
            t_power = field.square(t_power)
            if field.equals_public(t_power, 1):
                least = i
                break
        if least is None:
            return None
        b = pow(c, 1 << (m - least - 1), N)
        root = field.mul(root, field.public(b))
        b2 = b * b % N
        t = field.scale(b2, t)
        c = b2
        m = least
    if not field.is_zero(field.sub(field.square(root), value)):
        return None
    return root


def mont_to_jimplicit(
    field: ImplicitField,
    u: OracleHandle,
    v: OracleHandle,
    u2: OracleHandle,
    v2: OracleHandle,
) -> JImplicit:
    """Implicit form of the certified projective map; reuses u^2 and v^2."""
    Z = field.add(
        field.sub(field.scale(ALPHA_J * ALPHA_J, u2), field.scale(2 * ALPHA_J * A_J, u)),
        field.public(A_J * A_J - 1),
    )
    X = field.scale(GAMMA_J, v)
    U = field.scale(GAMMA_J * GAMMA_J, v2)
    W = field.square(Z)
    t = field.sub(field.scale(ALPHA_J, u), field.public(A_J))
    Y = field.sub(field.mul(t, U), W)
    V = field.scale(2, field.mul(X, Z))
    T = field.add(U, W)
    return JImplicit(X, Y, Z, U, V, W, T)


def lift_target(field: ImplicitField, target: OracleHandle, shift: int) -> Optional[tuple[JImplicit, int]]:
    u = field.add(target, field.public(shift))
    u2 = field.square(u)
    u3 = field.mul(u2, u)
    z = field.add(field.add(u3, field.scale(A_M, u2)), u)
    v = implicit_tonelli_shanks(field, z)
    if v is None:
        return None
    return mont_to_jimplicit(field, u, v, u2, z), oracle_root_sign(field, v)


def oracle_root_sign(field: ImplicitField, root: OracleHandle) -> int:
    """A reproducible public-label sign bit, not a correction to the algebra."""
    point = field.oracle.reveal_affine(root)
    if point is None:
        return 0
    return point[1] & 1


def implicit_batch_inverse(field: ImplicitField, values: list[OracleHandle]) -> list[OracleHandle]:
    """Montgomery batch inversion; zero entries are handled by recursion."""
    if not values:
        return []
    if len(values) == 1:
        if field.is_zero(values[0]):
            return [field.zero]
        return [field.power(values[0], N - 2)]
    prefix = [field.one]
    for value in values:
        prefix.append(field.mul(prefix[-1], value))
    if field.is_zero(prefix[-1]):
        middle = len(values) // 2
        return (
            implicit_batch_inverse(field, values[:middle])
            + implicit_batch_inverse(field, values[middle:])
        )
    inverse = field.power(prefix[-1], N - 2)
    result: list[OracleHandle] = [field.zero] * len(values)
    for index in range(len(values) - 1, -1, -1):
        result[index] = field.mul(prefix[index], inverse)
        inverse = field.mul(inverse, values[index])
    return result


def subtract_public_x_handles(
    field: ImplicitField, point: JImplicit, anchor: JPublic
) -> tuple[OracleHandle, OracleHandle]:
    """Numerator and denominator of x_J(point-anchor), projective anchor form."""
    xz = field.scale(INV2_MOD_N, point.V)
    numerator = field.sub(
        field.scale(anchor.Y * anchor.Z, xz),
        field.scale(anchor.X * anchor.W, point.Y),
    )
    denominator = field.scale(
        anchor.Z,
        field.sub(field.scale(anchor.W, point.W), field.scale(anchor.U, point.U)),
    )
    return numerator, denominator


def exhaustive_component(
    field: ImplicitField,
    point: JImplicit,
    base1: MontgomeryPoint,
    base2: MontgomeryPoint,
    modulus1: int,
    modulus2: int,
) -> tuple[int, int]:
    for v in range(modulus2):
        current = mont_mul(v, base2)
        for u in range(modulus1):
            if jimplicit_equals_public(field, point, mont_to_jpublic(current)):
                return u, v
            current = mont_add(current, base1)
    raise ValueError("prime-power component was not found by exhaustive search")


def solve_component(
    field: ImplicitField,
    point: JImplicit,
    base1: MontgomeryPoint,
    base2: MontgomeryPoint,
    modulus1: int,
    modulus2: int,
    giant_cap: int,
    block_size: int,
) -> tuple[int, int, dict]:
    """Solve point=[u]base1+[v]base2 with a public baby table."""
    if modulus1 <= 512:
        u, v = exhaustive_component(field, point, base1, base2, modulus1, modulus2)
        return u, v, {"method": "exhaustive", "giant_steps": 0, "baby_steps": modulus1 * modulus2}

    giant_count = min(math.isqrt(modulus1) + 1, giant_cap)
    baby_count = (modulus1 + giant_count - 1) // giant_count
    babies: dict[Optional[tuple[int, int]], list[tuple[int, MontgomeryPoint]]] = {}
    baby_point: MontgomeryPoint = None
    for j in range(baby_count):
        jacobi = mont_to_jpublic(baby_point)
        x, _ = jpublic_affine(jacobi)
        key = secp256k1_public(x)
        babies.setdefault(key, []).append((j, baby_point))
        baby_point = mont_add(baby_point, base1)

    giant_stride = mont_mul(baby_count, base1)
    giant_steps_done = 0
    for v in range(modulus2):
        anchor = mont_mul(v, base2)
        for start in range(0, giant_count, block_size):
            count = min(block_size, giant_count - start)
            block: list[tuple[int, MontgomeryPoint, OracleHandle, OracleHandle]] = []
            for offset in range(count):
                index = start + offset
                public_anchor = mont_to_jpublic(anchor)
                numerator, denominator = subtract_public_x_handles(field, point, public_anchor)
                block.append((index, anchor, numerator, denominator))
                anchor = mont_add(anchor, giant_stride)
            inverses = implicit_batch_inverse(field, [entry[3] for entry in block])
            for (index, anchor_point, numerator, _), inverse in zip(block, inverses):
                x_handle = field.mul(numerator, inverse)
                key = field.oracle.reveal_affine(x_handle)
                for baby_index, baby in babies.get(key, []):
                    candidate = index * baby_count + baby_index
                    if candidate >= modulus1:
                        continue
                    expected = mont_add(anchor_point, baby)
                    if jimplicit_equals_public(field, point, mont_to_jpublic(expected)):
                        return candidate, v, {
                            "method": "batched-bsgs",
                            "giant_steps": v * giant_count + index + 1,
                            "baby_steps": baby_count,
                            "baby_index": baby_index,
                            "giant_count_bound": giant_count,
                        }
            giant_steps_done += count
    raise ValueError("prime-power component was not found by BSGS")


def validate_parameters() -> None:
    if math.prod(prime ** exponent for prime, exponent in D1_FACTORIZATION) != D1:
        raise ValueError("incorrect d1 factorization")
    if D2 != 16 * 149 or M != D1 * D2:
        raise ValueError("incorrect auxiliary group order")
    if not mont_on_curve(G1_M) or not mont_on_curve(G2_M):
        raise ValueError("auxiliary generator is not on the Montgomery curve")
    if mont_mul(D1, G1_M) is not None or mont_mul(D1 // 2, G1_M) is None:
        raise ValueError("G1 order check failed")
    if mont_mul(D2, G2_M) is not None or mont_mul(D2 // 2, G2_M) is None:
        raise ValueError("G2 order check failed")
    if (A_J * A_J - 1 - ALPHA_J * ALPHA_J) % N:
        raise ValueError("Jacobi/Montgomery constants are inconsistent")
    if (GAMMA_J * GAMMA_J - 2 * ALPHA_J ** 3) % N:
        raise ValueError("Jacobi gamma constant is inconsistent")
    if not jpublic_valid(mont_to_jpublic(G1_M)) or not jpublic_valid(mont_to_jpublic(G2_M)):
        raise ValueError("generator map does not satisfy the Jacobi equation")


def recover_full_key(
    oracle,
    giant_cap: int = 65_536,
    block_size: int = 2048,
    max_shift: int = 16,
    progress: bool = False,
) -> dict:
    if giant_cap < 1 or block_size < 1 or max_shift < 0:
        raise ValueError("invalid search bounds")
    validate_parameters()
    started = time.monotonic()
    field = ImplicitField(oracle)
    target = oracle.target_key_handle()
    target_point = oracle.reveal_affine(target)
    initial_calls = oracle.sqdh_calls

    lifted = None
    shift_attempts = []
    for shift in range(max_shift + 1):
        before = oracle.sqdh_calls
        attempt = lift_target(field, target, shift)
        shift_attempts.append({"shift": shift, "sqdh_calls": oracle.sqdh_calls - before,
                               "quadratic_residue": attempt is not None})
        if attempt is not None:
            lifted = attempt[0]
            root_sign = attempt[1]
            break
        if progress:
            print(f"shift {shift}: non-residue", file=sys.stderr, flush=True)
    if lifted is None:
        raise ValueError("no quadratic-residue shift within the configured bound")
    if progress:
        print(f"lifted at shift {shift}; solving prime-power components", file=sys.stderr, flush=True)

    residues1: list[int] = []
    moduli1: list[int] = []
    residues2: list[int] = []
    moduli2: list[int] = []
    stages = []
    for prime, exponent in D1_FACTORIZATION:
        stage_started = time.monotonic()
        before = oracle.sqdh_calls
        modulus1 = prime ** exponent
        cofactor = D1 // modulus1
        projected = jimplicit_scalar(field, cofactor, lifted)
        base1 = mont_mul(cofactor, G1_M)
        base2 = mont_mul(cofactor, G2_M)
        modulus2 = prime ** D2_FACTORIZATION.get(prime, 0)
        if mont_mul(modulus1, base1) is not None or mont_mul(modulus2, base2) is not None:
            raise ValueError("projected public base has incorrect order")
        u, v, search = solve_component(
            field, projected, base1, base2, modulus1, modulus2, giant_cap, block_size
        )
        residues1.append(u)
        moduli1.append(modulus1)
        if modulus2 > 1:
            residues2.append(v)
            moduli2.append(modulus2)
        stage = {
            "prime": prime,
            "exponent": exponent,
            "modulus_u": modulus1,
            "modulus_v": modulus2,
            "residue_u": u,
            "residue_v": v,
            "sqdh_calls": oracle.sqdh_calls - before,
            "elapsed_seconds": time.monotonic() - stage_started,
            **search,
        }
        stages.append(stage)
        if progress:
            print(
                f"p={prime}^{exponent}: u={u}, v={v}, "
                f"SqDH={stage['sqdh_calls']}, time={stage['elapsed_seconds']:.2f}s",
                file=sys.stderr,
                flush=True,
            )

    coefficient1, reconstructed1 = crt(residues1, moduli1)
    coefficient2, reconstructed2 = crt(residues2, moduli2)
    if reconstructed1 != D1 or reconstructed2 != D2:
        raise ValueError("CRT did not reconstruct the certified basis orders")
    lifted_public = mont_add(mont_mul(coefficient1, G1_M), mont_mul(coefficient2, G2_M))
    if lifted_public is None:
        raise ValueError("reconstructed auxiliary point is at infinity")
    key = (lifted_public[0] - shift) % N
    recovered_point = secp256k1_public(key)
    if recovered_point != target_point:
        raise ValueError("full-key candidate failed the secp256k1 target check")

    return {
        "version": 1,
        "status": "recovered",
        "algorithm": "sealed-SqDH Jacobi-quartic Maurer-Wolf; independent prime-power PH and BSGS",
        "recovered_key_hex": hex(key),
        "shift": shift,
        "root_sign_label": root_sign,
        "coefficients": {"u_mod_d1": coefficient1, "v_mod_d2": coefficient2},
        "shift_attempts": shift_attempts,
        "stages": stages,
        "sqdh_calls": oracle.sqdh_calls - initial_calls,
        "elapsed_seconds": time.monotonic() - started,
        "verification": {
            "target_point": target_point,
            "recovered_point": recovered_point,
            "target_matches": True,
            "crt_modulus_u": reconstructed1,
            "crt_modulus_v": reconstructed2,
        },
        "scope": "Measured correctness-first benchmark recovery; not the paper's optimized 5,951-query chain.",
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("full-key-certificate.json"))
    parser.add_argument("--giant-cap", type=int, default=65_536)
    parser.add_argument("--block-size", type=int, default=2048)
    parser.add_argument("--max-shift", type=int, default=16)
    parser.add_argument("--seed-phrase", default="secp256k1-live-q57-cheon-2026")
    parser.add_argument("--quiet", action="store_true")
    args = parser.parse_args()
    oracle = create_sealed_sqdh_oracle(args.seed_phrase.encode())
    result = recover_full_key(
        oracle,
        giant_cap=args.giant_cap,
        block_size=args.block_size,
        max_shift=args.max_shift,
        progress=not args.quiet,
    )
    args.output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "status": result["status"],
        "recovered_key_hex": result["recovered_key_hex"],
        "shift": result["shift"],
        "sqdh_calls": result["sqdh_calls"],
        "elapsed_seconds": result["elapsed_seconds"],
        "output": str(args.output),
    }, indent=2))


if __name__ == "__main__":
    main()
