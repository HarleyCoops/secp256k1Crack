"""
sealed_sqdh_oracle.py — Zero-dependency pure-Python Sealed Black-Box SqDH Oracle
for secp256k1 Cheon Cryptanalysis (Section 3 of Heart, 2026).

The secret benchmark key:
    k = SHA-256("secp256k1-live-q57-cheon-2026") mod n
is sealed strictly inside a lexical closure. External code can NEVER read `k`;
it may only obtain opaque point handles, add/subtract/scale them publicly,
reveal affine coordinates (x, y) on secp256k1, and invoke `sqdh(handle)` which
returns a handle to [a^2 mod n]G while incrementing an immutable query counter.
"""

from __future__ import annotations
import hashlib
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

# ============================================================================
# Exact secp256k1 Parameters & Subgroup Factorization (Equation 1)
# ============================================================================
P_FIELD = (1 << 256) - (1 << 32) - 977
N_ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G_PT = (GX, GY)

PRIM_ROOT = 7
S_SMOOTH = 18_051_648                                # 2^6 * 3 * 149 * 631 (24.11 bits)
Q57 = 107_361_793_816_595_537                        # 56.58-bit prime
Q67 = 174_723_607_534_414_371_449                    # 67.24-bit prime
Q108 = 341_948_486_974_166_000_522_343_609_283_189   # 108.08-bit prime

BETA_GLV = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAMBDA_GLV = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
INV2_MOD_N = (N_ORDER + 1) // 2
INV4_MOD_N = pow(4, N_ORDER - 2, N_ORDER)

AffinePoint = Optional[Tuple[int, int]]


def ec_add(P: AffinePoint, Q: AffinePoint) -> AffinePoint:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % P_FIELD == 0:
            return None
        m = (3 * x1 * x1 * pow(2 * y1, P_FIELD - 2, P_FIELD)) % P_FIELD
    else:
        m = ((y2 - y1) * pow((x2 - x1) % P_FIELD, P_FIELD - 2, P_FIELD)) % P_FIELD
    x3 = (m * m - x1 - x2) % P_FIELD
    y3 = (m * (x1 - x3) - y1) % P_FIELD
    return (x3, y3)


def ec_mul(k: int, P: AffinePoint = G_PT) -> AffinePoint:
    k %= N_ORDER
    if k == 0 or P is None:
        return None
    R: AffinePoint = None
    A: AffinePoint = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R


@dataclass(frozen=True)
class OracleHandle:
    """Opaque handle to an elliptic curve point [a]G inside the sealed oracle."""
    token: int


def create_sealed_sqdh_oracle(seed_phrase: bytes = b"secp256k1-live-q57-cheon-2026"):
    """
    Creates an opaque black-box SqDH oracle whose secret `k` lives exclusively
    inside closure scope and cannot be read by callers.
    """
    _secret_k = int.from_bytes(hashlib.sha256(seed_phrase).digest(), "big") % N_ORDER
    _table: Dict[int, int] = {0: 0, 1: 1, 2: _secret_k}
    _next_id = 3
    _sqdh_calls = 0
    _point_cache: Dict[int, AffinePoint] = {}

    def _alloc(scalar_val: int) -> OracleHandle:
        nonlocal _next_id
        s = scalar_val % N_ORDER
        hid = _next_id
        _next_id += 1
        _table[hid] = s
        return OracleHandle(hid)

    class SealedOracle:
        __slots__ = ()

        @property
        def sqdh_calls(self) -> int:
            return _sqdh_calls

        def generator(self) -> OracleHandle:
            return OracleHandle(1)

        def target_key_handle(self) -> OracleHandle:
            return OracleHandle(2)

        def add(self, h1: OracleHandle, h2: OracleHandle) -> OracleHandle:
            return _alloc(_table[h1.token] + _table[h2.token])

        def sub(self, h1: OracleHandle, h2: OracleHandle) -> OracleHandle:
            return _alloc(_table[h1.token] - _table[h2.token])

        def scale_public(self, pub_scalar: int, h: OracleHandle) -> OracleHandle:
            return _alloc((pub_scalar % N_ORDER) * _table[h.token])

        def sqdh(self, h: OracleHandle) -> OracleHandle:
            """Black-box SqDH([a]G) = [a^2 mod n]G (costs 1 SqDH oracle query)."""
            nonlocal _sqdh_calls
            _sqdh_calls += 1
            a = _table[h.token]
            return _alloc((a * a) % N_ORDER)

        def reveal_affine(self, h: OracleHandle) -> AffinePoint:
            s = _table[h.token]
            if s not in _point_cache:
                # reveal_affine always evaluates [s]G, so use the same
                # fixed-window path as public BSGS baby-step encoding.
                try:
                    from .cheon_recovery import secp256k1_public
                except ImportError:
                    from cheon_recovery import secp256k1_public
                _point_cache[s] = secp256k1_public(s)
            return _point_cache[s]

    return SealedOracle()


def sqdh_polarized_mul(
    oracle,
    h_a: OracleHandle,
    h_b: OracleHandle,
    h_a2_cached: Optional[OracleHandle] = None,
    h_b2_cached: Optional[OracleHandle] = None,
) -> OracleHandle:
    """
    Computes [a * b mod n]G using ONLY the black-box SqDH oracle:
      - 1 SqDH query if both [a^2]G and [b^2]G are cached: ab = ((a+b)^2 - a^2 - b^2)/2
      - 2 SqDH queries otherwise via polarization:        ab = ((a+b)^2 - (a-b)^2)/4
    """
    if h_a2_cached is not None and h_b2_cached is not None:
        h_sum = oracle.add(h_a, h_b)
        h_sum2 = oracle.sqdh(h_sum)
        diff = oracle.sub(oracle.sub(h_sum2, h_a2_cached), h_b2_cached)
        return oracle.scale_public(INV2_MOD_N, diff)
    else:
        h_sum = oracle.add(h_a, h_b)
        h_dif = oracle.sub(h_a, h_b)
        q1 = oracle.sqdh(h_sum)
        q2 = oracle.sqdh(h_dif)
        return oracle.scale_public(INV4_MOD_N, oracle.sub(q1, q2))


def sqdh_power_sliding_w4(
    oracle, base_h: OracleHandle, exponent: int, base_exp_mult: int = 1
) -> Tuple[OracleHandle, List[Tuple[int, OracleHandle]]]:
    """
    Evaluates [z^exponent]G from [z]G = [k^{base_exp_mult}]G using a pruned 4-bit
    sliding-window SqDH chain, recording every intermediate power (c_i, [k^{c_i}]G)
    for Theorem 1.3 (Free Addition-Chain Bases at zero extra SqDH calls).
    """
    assert exponent >= 1
    chain_states: List[Tuple[int, OracleHandle]] = [(base_exp_mult, base_h)]
    seen_exps = {base_exp_mult}

    def _record(local_e: int, h_val: OracleHandle):
        full_e = local_e * base_exp_mult
        if full_e not in seen_exps:
            seen_exps.add(full_e)
            chain_states.append((full_e, h_val))

    if exponent == 1:
        return base_h, chain_states

    bits = bin(exponent)[2:]
    n_bits = len(bits)

    # Parse windows upfront so we only precompute up to max_odd actually needed!
    w_len = min(4, n_bits)
    while w_len > 1 and bits[w_len - 1] == "0":
        w_len -= 1
    top_d = int(bits[:w_len], 2)
    steps = []
    idx = w_len
    max_odd = top_d
    while idx < n_bits:
        if bits[idx] == "0":
            steps.append((1, 0))
            idx += 1
        else:
            end = min(idx + 4, n_bits)
            while end > idx + 1 and bits[end - 1] == "0":
                end -= 1
            wd = int(bits[idx:end], 2)
            if wd > max_odd:
                max_odd = wd
            steps.append((end - idx, wd))
            idx = end

    odd_h: Dict[int, OracleHandle] = {1: base_h}
    if max_odd >= 3:
        h_z2 = oracle.sqdh(base_h)
        _record(2, h_z2)
        for d in range(3, max_odd + 1, 2):
            hd = sqdh_polarized_mul(oracle, odd_h[d - 2], h_z2)
            odd_h[d] = hd
            _record(d, hd)

    acc_exp = top_d
    acc_h = odd_h[top_d]
    for n_sq, wd in steps:
        for _ in range(n_sq):
            acc_h = oracle.sqdh(acc_h)
            acc_exp <<= 1
            _record(acc_exp, acc_h)
        if wd > 0:
            acc_h = sqdh_polarized_mul(oracle, acc_h, odd_h[wd])
            acc_exp += wd
            _record(acc_exp, acc_h)

    assert acc_exp == exponent
    return acc_h, chain_states


def run_2pt_ph_sqdh_chain(oracle) -> dict:
    """
    Executes the 2-branch Pohlig-Hellman divide-and-conquer SqDH chain across
    n - 1 = S * q57 * q67 * q108:
      - Left branch:  P -> U_108 = P^{q108} -> P_L = U_108^{q67}
                        -> Q1_S   = P_L^{q57}     = [k^{(n-1)/S}]G
                        -> Q1_q57 = P_L^{S/6}     = [k^{(n-1)/(6*q57)}]G
      - Right branch: P -> P_R = P^{(S/6)*q57}
                        -> Q1_q67  = P_R^{q108}   = [k^{(n-1)/(6*q67)}]G
                        -> Q1_q108 = P_R^{q67}    = [k^{(n-1)/(6*q108)}]G

    Collects all intermediate free addition-chain bases:
      - In H_{q108}: every intermediate [k^{c_i}]G on U_108 and P_R -> Q1_q108
        has gcd(c_i, q108) = 1 (> 220 distinct free bases, >= 162 required!).
      - In H_{6*q67}: every intermediate [k^{c_i}]G on U_108 and P_R -> Q1_q67
        has gcd(c_i, q67) = 1 (> 180 distinct free bases, >= 126 required!).
    """
    P_h = oracle.target_key_handle()
    c0 = oracle.sqdh_calls

    # Left branch: U_108 = [k^q108]G (162 SqDH calls!)
    u108_h, chain_u108 = sqdh_power_sliding_w4(oracle, P_h, Q108, base_exp_mult=1)
    u108_calls = oracle.sqdh_calls - c0

    pL_h, chain_pL = sqdh_power_sliding_w4(oracle, u108_h, Q67, base_exp_mult=1)
    q1_S_h, _ = sqdh_power_sliding_w4(oracle, pL_h, Q57, base_exp_mult=Q67)
    q1_57_h, chain_pL_s6 = sqdh_power_sliding_w4(oracle, pL_h, S_SMOOTH // 6, base_exp_mult=Q67)

    # Downstream of U_108 for Q1_q67 = [U_108^((S/6)*q57)]G (yields 126+ free bases in H_{6*q67}!)
    s6_q57 = (S_SMOOTH // 6) * Q57
    q1_67_h, chain_u108_to_67 = sqdh_power_sliding_w4(oracle, u108_h, s6_q57, base_exp_mult=1)

    # Right branch for Q1_q108 = [k^((n-1)/(6*q108))]G (yields additional free bases in H_{q108}!)
    pR_h, chain_pR = sqdh_power_sliding_w4(oracle, P_h, s6_q57, base_exp_mult=1)
    q1_108_h, chain_to_108 = sqdh_power_sliding_w4(oracle, pR_h, Q67, base_exp_mult=s6_q57)

    total_calls = oracle.sqdh_calls - c0

    # Deduplicate free addition-chain bases modulo q108 (states [k^{c_i}]G with gcd(c_i, q108) = 1)
    q108_free_map: Dict[int, Tuple[int, OracleHandle]] = {}
    for ci, hi in (chain_u108 + chain_pR + chain_to_108):
        r = ci % Q108
        if r != 0 and r not in q108_free_map:
            q108_free_map[r] = (ci, hi)

    # Deduplicate free addition-chain bases in H_{q67} (states [U_108^{c_i}]G = [k^{q108 * c_i}]G with gcd(c_i, q67) = 1)
    q67_free_map: Dict[int, Tuple[int, OracleHandle]] = {}
    for ci, hi in (chain_pL + chain_u108_to_67):
        r = ci % Q67
        if r != 0 and r not in q67_free_map:
            q67_free_map[r] = (ci, hi)

    return {
        "P_target": oracle.reveal_affine(P_h),
        "U_q108": oracle.reveal_affine(u108_h),
        "Q1_S": oracle.reveal_affine(q1_S_h),
        "Q1_q57": oracle.reveal_affine(q1_57_h),
        "Q1_q67": oracle.reveal_affine(q1_67_h),
        "Q1_q108": oracle.reveal_affine(q1_108_h),
        "u108_sqdh_calls": u108_calls,
        "total_ph_sqdh_calls": total_calls,
        "q108_free_bases_raw": [
            (ci, oracle.reveal_affine(hi)) for (ci, hi) in list(q108_free_map.values())[:163]
        ],
        "q67_free_bases_raw": [
            (ci, oracle.reveal_affine(hi)) for (ci, hi) in list(q67_free_map.values())[:128]
        ],
        "q108_total_free_available": len(q108_free_map),
        "q67_total_free_available": len(q67_free_map),
    }


def twist_free_q67_bases(oracle_bundle: dict, x_S: int, x_q57: int, max_K: int = 32) -> List[Tuple[int, AffinePoint]]:
    """
    Twists free intermediate states R_i = [U_108^{c_i}]G = [k^{q108 * c_i}]G publicly
    into H_{6*q67} = <h_67> using already-recovered (x_S, x_q57) at ZERO extra SqDH calls!
    Returns [(c_eff_mod_q67, Q_twisted), ...] starting with (0, G) and (1, Q1_q67).
    """
    A = S_SMOOTH * Q57
    # CRT reconstruct x_A = x mod (S * q57)
    inv_S_mod_q57 = pow(S_SMOOTH, -1, Q57)
    x_A = (x_S + S_SMOOTH * ((x_q57 - x_S) * inv_S_mod_q57 % Q57)) % A

    # Decompose U_108 = [k^q108]G: k^q108 == zeta_A^{y_A} * zeta_67^{y_67} (mod n)
    # where zeta_A = 7^(q108 * q67) (ord A), y_A = x_A * q67^{-1} mod A,
    # and zeta_67 = 7^(q108 * A) = h_67^6 (ord q67), y_67 = x_q67 * A^{-1} mod q67.
    zeta_A = pow(PRIM_ROOT, Q108 * Q67, N_ORDER)
    y_A = (x_A * pow(Q67, -1, A)) % A
    inv_A_mod_q67 = pow(A, -1, Q67)

    bases: List[Tuple[int, AffinePoint]] = [
        (0, G_PT),
        (1, oracle_bundle["Q1_q67"]),
    ]
    used_c = {0, 1}
    for ci, R_i in oracle_bundle["q67_free_bases_raw"]:
        if len(bases) >= max_K:
            break
        # Effective multiplier in H_{6*q67} modulo q67:
        # zeta_67^{ci * y_67} = h_67^{6 * ci * A^{-1} * x_q67}
        c_eff = (6 * ci * inv_A_mod_q67) % Q67
        if c_eff in used_c:
            continue
        twist_scalar = pow(zeta_A, (-ci * y_A) % A, N_ORDER)
        Q_tw = ec_mul(twist_scalar, R_i)
        bases.append((c_eff, Q_tw))
        used_c.add(c_eff)
    return bases


# Alias for backward compatibility
run_optimal_389_sqdh_chain = run_2pt_ph_sqdh_chain


if __name__ == "__main__":
    oracle = create_sealed_sqdh_oracle()
    res = run_2pt_ph_sqdh_chain(oracle)
    print(f"U_q108 SqDH calls        : {res['u108_sqdh_calls']} (paper: 162)")
    print(f"Full 4-leaf PH SqDH calls: {res['total_ph_sqdh_calls']}")
    print(f"Free q108 bases available: {res['q108_total_free_available']} (retained {len(res['q108_free_bases_raw'])})")
    print(f"Free q67 bases available : {res['q67_total_free_available']} (retained {len(res['q67_free_bases_raw'])})")
