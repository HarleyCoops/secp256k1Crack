import hashlib
import json
import random
import unittest
from pathlib import Path

from cheon_recovery import (
    BENCHMARK_LABEL, GX, GY, N, PAPER_X67, Q67, FixedBaseTable, Subgroup,
    ec_affine, ec_canonical_x, ec_scalar, make_step_sizes, toy_exhaustive,
    recover, verify_paper, verify_transcript,
)


ROOT = Path(__file__).resolve().parent
OUT = ROOT / "test_outputs"


class CheonRecoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        OUT.mkdir(exist_ok=True)

    def test_all_396_toy_indices(self):
        result = toy_exhaustive()
        self.assertEqual(result["indices_checked"], 396)
        self.assertEqual(result["lookup_entries"], 66)
        self.assertEqual(result["candidates_per_observation"], 6)

    def test_published_residues_and_crt(self):
        result = verify_paper()
        self.assertTrue(result["q67"]["verified"])
        self.assertEqual(result["q67"]["residue_mod_q67"], PAPER_X67)
        self.assertTrue(result["CRT"]["matches_paper"])
        self.assertTrue(result["CRT"]["q108_power_certificate"])

    def test_fixed_base_against_double_and_add(self):
        table = FixedBaseTable((GX, GY), 4)
        rng = random.Random(20261203)
        for scalar in list(range(40)) + [rng.getrandbits(256) for _ in range(12)]:
            with self.subTest(scalar=scalar):
                self.assertEqual(ec_affine(table.multiply(scalar)), ec_affine(ec_scalar(scalar)))

    def test_field_collision_and_complete_replay(self):
        group = Subgroup(397, 7, 11)
        x = 321
        observation = group.observation(pow(7, x, 397))
        path = OUT / "field-transcript.json"
        result = recover("field", group, observation, None, 1, 4, 0, 1000,
                         "unit-field", 4, path)
        self.assertEqual(result["status"], "recovered")
        self.assertEqual(result["collision"]["full_residue"], x % 66)
        self.assertTrue(verify_transcript(path, replay=True)["path_replayed"])

    def test_parallel_field_collision(self):
        group = Subgroup(397, 7, 11)
        x = 173
        observation = group.observation(pow(7, x, 397))
        path = OUT / "parallel-transcript.json"
        result = recover("field", group, observation, None, 2, 6, 0, 1000,
                         "unit-parallel", 4, path)
        self.assertEqual(result["status"], "recovered")
        self.assertEqual(result["collision"]["full_residue"], x % 66)
        self.assertTrue(verify_transcript(path, replay=True)["valid"])

    def test_ec_engine_runs_full_size_walks(self):
        group = Subgroup(N, 7, Q67)
        k = int.from_bytes(hashlib.sha256(BENCHMARK_LABEL).digest(), "big") % N
        aux = ec_affine(ec_scalar(group.observation(k)))
        path = OUT / "ec-budget.json"
        result = recover("ec", group, 1, aux, 1, 2, 0, 2,
                         "unit-ec-budget", 4, path)
        self.assertIn(result["status"], ("recovered", "not_found_within_budget"))
        self.assertEqual(result["parameters"]["subgroup_order"], 6 * Q67)
        if result["status"] == "recovered":
            self.assertTrue(verify_transcript(path, replay=True)["valid"])

    def test_full_scale_constructed_ec_collision(self):
        """Full-size test vector, deliberately not represented as a search run."""
        group = Subgroup(N, 7, Q67)
        k = int.from_bytes(hashlib.sha256(BENCHMARK_LABEL).digest(), "big") % N
        observation = group.observation(k)
        aux = ec_affine(ec_scalar(observation))
        full = group.lift(observation, PAPER_X67)
        self.assertIsNotNone(full)
        e1 = 123
        e0 = (e1 + PAPER_X67) % group.order
        v0 = pow(group.h, e0, N)
        v1 = pow(group.h, e1, N)
        point0 = ec_affine(ec_scalar(v0))
        point1 = ec_affine(ec_scalar(v1, aux))
        self.assertNotEqual(point0, point1)  # nontrivial mu_6 lift
        self.assertEqual(ec_canonical_x(point0), ec_canonical_x(point1))
        params = group.parameters(1, make_step_sizes("constructed-full-scale", group.order),
                                  0, "ec", aux)
        records = []
        for number, (base, exponent, value, point) in enumerate(((0, e0, v0, point0),
                                                                (1, e1, v1, point1))):
            records.append({
                "worker": 0, "walk": number, "base": base,
                "seed_exponent": exponent, "exponent": exponent, "steps": 0,
                "value": value, "canonical": ec_canonical_x(point),
                "point": {"x": point[0], "y": point[1]},
            })
        data = {
            "version": 1,
            "construction": "full-size algebraic test vector; not a measured collision search",
            "parameters": params,
            "seed": "constructed-full-scale",
            "distinguished_points": records,
            "collision": {"residue": PAPER_X67, "full_residue": full},
        }
        path = OUT / "constructed-full-scale-ec.json"
        path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
        result = verify_transcript(path, replay=True)
        self.assertEqual(result["residue_mod_q"], PAPER_X67)
        self.assertEqual(result["full_residue_mod_6q"], full)
        tampered = dict(data)
        tampered["collision"] = {"residue": PAPER_X67 + 1, "full_residue": full}
        bad_path = OUT / "tampered-transcript.json"
        bad_path.write_text(json.dumps(tampered), encoding="utf-8")
        with self.assertRaises(ValueError):
            verify_transcript(bad_path)


if __name__ == "__main__":
    unittest.main(verbosity=2)
