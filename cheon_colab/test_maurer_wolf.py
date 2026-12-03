import unittest

from cheon_recovery import N
from maurer_wolf import (
    A_M,
    D1,
    D2,
    G1_M,
    G2_M,
    ImplicitField,
    exhaustive_component,
    implicit_batch_inverse,
    implicit_tonelli_shanks,
    jimplicit_add,
    jimplicit_double,
    jimplicit_equals_public,
    jimplicit_scalar,
    mont_add,
    mont_mul,
    mont_on_curve,
    mont_to_jimplicit,
    mont_to_jpublic,
    jpublic_valid,
    solve_component,
    validate_parameters,
)
from sealed_sqdh_oracle import create_sealed_sqdh_oracle


class MaurerWolfTests(unittest.TestCase):
    def setUp(self):
        self.oracle = create_sealed_sqdh_oracle()
        self.field = ImplicitField(self.oracle)

    def implicit_map(self, point):
        u, v = point
        return mont_to_jimplicit(
            self.field,
            self.field.public(u),
            self.field.public(v),
            self.field.public(u * u),
            self.field.public(v * v),
        )

    def test_parameters_maps_and_doubling(self):
        validate_parameters()
        for coefficients in ((1, 0), (0, 1), (7, 3), (12345, 1257)):
            point = mont_add(mont_mul(coefficients[0], G1_M), mont_mul(coefficients[1], G2_M))
            public = mont_to_jpublic(point)
            self.assertTrue(jpublic_valid(public))
            implicit = self.implicit_map(point)
            self.assertTrue(jimplicit_equals_public(self.field, implicit, public))
            doubled = jimplicit_double(self.field, implicit)
            expected = mont_to_jpublic(mont_mul(2, point))
            self.assertTrue(jimplicit_equals_public(self.field, doubled, expected))

    def test_strongly_unified_addition(self):
        first_m = mont_add(mont_mul(17, G1_M), mont_mul(11, G2_M))
        second_m = mont_add(mont_mul(29, G1_M), mont_mul(5, G2_M))
        first = self.implicit_map(first_m)
        second = self.implicit_map(second_m)
        result = jimplicit_add(self.field, first, second)
        expected = mont_to_jpublic(mont_add(first_m, second_m))
        self.assertTrue(jimplicit_equals_public(self.field, result, expected))

    def test_implicit_square_root_and_zero_safe_batch_inverse(self):
        for value in (0, 1, 4, pow(123456789, 2, N)):
            root = implicit_tonelli_shanks(self.field, self.field.public(value))
            self.assertIsNotNone(root)
            self.assertTrue(self.field.equals_public(self.field.square(root), value))
        self.assertIsNone(implicit_tonelli_shanks(self.field, self.field.public(7)))
        values = [2, 0, 3, 123456789]
        inverses = implicit_batch_inverse(self.field, [self.field.public(x) for x in values])
        for value, inverse in zip(values, inverses):
            self.assertTrue(self.field.equals_public(inverse, pow(value, -1, N) if value else 0))

    def test_rank_two_16_component(self):
        coefficient1 = 11905741394698842949377887493906491215819039925776960056546442721406226577
        coefficient2 = 1257
        point_m = mont_add(mont_mul(coefficient1, G1_M), mont_mul(coefficient2, G2_M))
        root = self.implicit_map(point_m)
        cofactor = D1 // 16
        projected = jimplicit_scalar(self.field, cofactor, root)
        base1 = mont_mul(cofactor, G1_M)
        base2 = mont_mul(cofactor, G2_M)
        u, v, search = solve_component(self.field, projected, base1, base2, 16, 16, 1024, 128)
        self.assertEqual((u, v), (coefficient1 % 16, coefficient2 % 16))
        self.assertEqual(search["method"], "exhaustive")

    def test_rank_two_149_component(self):
        coefficient1 = 11905741394698842949377887493906491215819039925776960056546442721406226577
        coefficient2 = 1257
        point_m = mont_add(mont_mul(coefficient1, G1_M), mont_mul(coefficient2, G2_M))
        self.assertTrue(mont_on_curve(point_m))
        root = self.implicit_map(point_m)
        cofactor = D1 // 149
        projected = jimplicit_scalar(self.field, cofactor, root)
        base1 = mont_mul(cofactor, G1_M)
        base2 = mont_mul(cofactor, G2_M)
        u, v, search = solve_component(self.field, projected, base1, base2, 149, 149, 1024, 64)
        self.assertEqual((u, v), (coefficient1 % 149, coefficient2 % 149))
        self.assertEqual(search["method"], "exhaustive")

    def test_rank_one_4943_component_with_bsgs(self):
        coefficient1 = 11905741394698842949377887493906491215819039925776960056546442721406226577
        coefficient2 = 1257
        point_m = mont_add(mont_mul(coefficient1, G1_M), mont_mul(coefficient2, G2_M))
        root = self.implicit_map(point_m)
        cofactor = D1 // 4943
        projected = jimplicit_scalar(self.field, cofactor, root)
        base1 = mont_mul(cofactor, G1_M)
        base2 = mont_mul(cofactor, G2_M)
        u, v, search = solve_component(self.field, projected, base1, base2, 4943, 1, 1024, 64)
        self.assertEqual((u, v), (coefficient1 % 4943, 0))
        self.assertEqual(search["method"], "batched-bsgs")


if __name__ == "__main__":
    unittest.main(verbosity=2)
