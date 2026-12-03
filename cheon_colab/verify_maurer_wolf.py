#!/usr/bin/env python3
"""Independently verify a full-key Maurer--Wolf recovery certificate."""

import argparse
import json
from pathlib import Path

from cheon_recovery import N, crt, secp256k1_public
from maurer_wolf import D1, D2, G1_M, G2_M, mont_add, mont_mul, validate_parameters


def verify_certificate(path: Path) -> dict:
    data = json.loads(path.read_text(encoding="utf-8"))
    validate_parameters()
    assert data["status"] == "recovered"
    key = int(data["recovered_key_hex"], 0)
    assert 1 <= key < N
    target = tuple(data["verification"]["target_point"])
    recovered = tuple(data["verification"]["recovered_point"])
    assert secp256k1_public(key) == target == recovered
    assert data["verification"]["target_matches"] is True

    moduli_u = [stage["modulus_u"] for stage in data["stages"]]
    residues_u = [stage["residue_u"] for stage in data["stages"]]
    coefficient_u, modulus_u = crt(residues_u, moduli_u)
    rank2 = [stage for stage in data["stages"] if stage["modulus_v"] > 1]
    coefficient_v, modulus_v = crt(
        [stage["residue_v"] for stage in rank2],
        [stage["modulus_v"] for stage in rank2],
    )
    assert modulus_u == D1 == data["verification"]["crt_modulus_u"]
    assert modulus_v == D2 == data["verification"]["crt_modulus_v"]
    assert coefficient_u == data["coefficients"]["u_mod_d1"]
    assert coefficient_v == data["coefficients"]["v_mod_d2"]
    lifted = mont_add(mont_mul(coefficient_u, G1_M), mont_mul(coefficient_v, G2_M))
    assert lifted is not None and (lifted[0] - data["shift"]) % N == key

    for stage in data["stages"]:
        if stage["method"] != "batched-bsgs":
            continue
        baby_index = stage["residue_u"] % stage["baby_steps"]
        giant_index = stage["residue_u"] // stage["baby_steps"]
        assert stage["baby_index"] == baby_index
        assert stage["giant_steps"] == giant_index + 1
        assert stage["giant_steps"] <= stage["giant_count_bound"]
    measured = sum(stage["sqdh_calls"] for stage in data["stages"])
    measured += sum(attempt["sqdh_calls"] for attempt in data["shift_attempts"])
    assert measured == data["sqdh_calls"]
    return {
        "valid": True,
        "key_matches_target": True,
        "coefficient_u": coefficient_u,
        "coefficient_v": coefficient_v,
        "stages": len(data["stages"]),
        "sqdh_calls": measured,
        "elapsed_seconds": data["elapsed_seconds"],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify_certificate(args.certificate), indent=2))


if __name__ == "__main__":
    main()
