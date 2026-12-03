#!/usr/bin/env python3
"""Cheon subgroup recovery for scalar or secp256k1 auxiliary observations.

The unknown is x = ind_generator(k).  If d = (n - 1) / (6q), the auxiliary
observation is k^d = h^x, where h = generator^d has order 6q.  A collision
in the mu_6 quotient recovers x mod q; testing six lifts against the original
observation recovers x mod 6q.

This is an exact, parallel CPU implementation, not a GPU performance model.
Use --help on any subcommand for inputs.  No third-party packages are needed.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import multiprocessing as mp
import os
import queue
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable, Optional

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
S = 18_051_648
Q57 = 107_361_793_816_595_537
Q67 = 174_723_607_534_414_371_449
Q108 = 341_948_486_974_166_000_522_343_609_283_189
PAPER_XS = 3_596_000
PAPER_X57 = 17_723_174_002_147_990
PAPER_X67 = 172_529_964_261_399_068_466
PAPER_X148 = 241_294_562_934_865_584_317_704_249_645_133_904_082_156_064
PAPER_KQ108 = int("c271accd1bd415b2367eafd4aa9a403d7083abf249f1b056af48a1e11f99c7a5", 16)
BENCHMARK_LABEL = b"secp256k1-live-q57-cheon-2026"

Point = Optional[tuple[int, int, int]]  # Jacobian; None is infinity.
AffinePoint = Optional[tuple[int, int]]


def inv(a: int, m: int) -> int:
    return pow(a % m, -1, m)


def crt(residues: Iterable[int], moduli: Iterable[int]) -> tuple[int, int]:
    """Return (x, product_modulus) for pairwise-coprime moduli."""
    rs, ms = list(residues), list(moduli)
    if not rs or len(rs) != len(ms):
        raise ValueError("CRT needs equally sized, nonempty residue/modulus lists")
    modulus = math.prod(ms)
    x = 0
    for r, m in zip(rs, ms):
        if not 0 <= r < m:
            raise ValueError("CRT residue is outside its modulus")
        partial = modulus // m
        x = (x + r * partial * inv(partial, m)) % modulus
    return x, modulus


def int_bytes(x: int) -> bytes:
    return x.to_bytes(max(1, (x.bit_length() + 7) // 8), "big")


def derive_int(seed: str, label: str, modulus: int) -> int:
    return int.from_bytes(hashlib.sha256(seed.encode() + b":" + label.encode()).digest(), "big") % modulus


def make_step_sizes(seed: str, subgroup_order: int, count: int = 64) -> list[int]:
    result = []
    for j in range(count):
        value = derive_int(seed, f"step/{j}", subgroup_order - 1) + 1
        result.append(value)
    return result


def branch_index(canonical: int, count: int) -> int:
    digest = hashlib.blake2b(int_bytes(canonical), digest_size=8, person=b"CheonRho").digest()
    return int.from_bytes(digest, "big") % count


@dataclass(frozen=True)
class Subgroup:
    modulus: int
    generator: int
    q: int

    @property
    def order(self) -> int:
        return 6 * self.q

    @property
    def d(self) -> int:
        if (self.modulus - 1) % self.order:
            raise ValueError("6q must divide modulus - 1")
        return (self.modulus - 1) // self.order

    @property
    def h(self) -> int:
        return pow(self.generator, self.d, self.modulus)

    @property
    def zeta(self) -> int:
        return pow(self.h, self.q, self.modulus)

    def validate(self) -> None:
        if self.modulus < 7 or self.q < 2:
            raise ValueError("modulus and q are too small")
        if not 1 < self.generator < self.modulus:
            raise ValueError("generator is outside the field")
        if (self.modulus - 1) % self.order:
            raise ValueError("6q must divide modulus - 1")
        h, zeta = self.h, self.zeta
        if pow(h, self.order, self.modulus) != 1:
            raise ValueError("h does not have the required subgroup order")
        if pow(h, self.order // 2, self.modulus) == 1 or pow(h, self.order // 3, self.modulus) == 1:
            raise ValueError("h has smaller-than-expected order")
        if pow(zeta, 6, self.modulus) != 1 or zeta in (0, 1):
            raise ValueError("invalid mu_6 generator")
        if pow(zeta, 2, self.modulus) == 1 or pow(zeta, 3, self.modulus) == 1:
            raise ValueError("mu_6 generator does not have exact order six")

    def observation(self, k: int) -> int:
        return pow(k, self.d, self.modulus)

    def orbit(self, value: int) -> tuple[int, ...]:
        return tuple(value * pow(self.zeta, j, self.modulus) % self.modulus for j in range(6))

    def canonical(self, value: int) -> int:
        return min(self.orbit(value))

    def quotient_ok(self, observation: int, residue: int) -> bool:
        observation %= self.modulus
        if pow(observation, self.order, self.modulus) != 1:
            return False
        ratio = observation * inv(pow(self.h, residue % self.q, self.modulus), self.modulus) % self.modulus
        return ratio in self.orbit(1)

    def lift(self, observation: int, residue: int) -> Optional[int]:
        if not self.quotient_ok(observation, residue):
            return None
        for j in range(6):
            candidate = residue % self.q + j * self.q
            if pow(self.h, candidate, self.modulus) == observation % self.modulus:
                return candidate
        return None

    def parameters(self, observation: int, steps: list[int], dp_bits: int, mode: str,
                   aux: Optional[AffinePoint] = None) -> dict[str, Any]:
        result: dict[str, Any] = {
            "mode": mode,
            "modulus": self.modulus,
            "generator": self.generator,
            "q": self.q,
            "subgroup_order": self.order,
            "d": self.d,
            "h": self.h,
            "zeta": self.zeta,
            "step_sizes": steps,
            "dp_bits": dp_bits,
            "canonical": "mu6-min",
        }
        if mode == "field":
            result["observation"] = observation
        else:
            if aux is None:
                raise ValueError("EC mode needs an auxiliary point")
            result["auxiliary_point"] = {"x": aux[0], "y": aux[1]}
        return result


# secp256k1 Jacobian arithmetic.  Fixed-window tables remove doublings from
# each walk evaluation; workers batch-normalize their current walk points.
def ec_double(a: Point) -> Point:
    if a is None or a[1] == 0:
        return None
    x, y, z = a
    aa = x * x % P
    bb = y * y % P
    cc = bb * bb % P
    dd = 2 * ((x + bb) * (x + bb) - aa - cc) % P
    ee = 3 * aa % P
    ff = ee * ee % P
    x3 = (ff - 2 * dd) % P
    y3 = (ee * (dd - x3) - 8 * cc) % P
    z3 = 2 * y * z % P
    return x3, y3, z3


def ec_add(a: Point, b: Point) -> Point:
    if a is None:
        return b
    if b is None:
        return a
    x1, y1, z1 = a
    x2, y2, z2 = b
    z1s, z2s = z1 * z1 % P, z2 * z2 % P
    u1, u2 = x1 * z2s % P, x2 * z1s % P
    s1, s2 = y1 * z2 * z2s % P, y2 * z1 * z1s % P
    h, r = (u2 - u1) % P, (s2 - s1) % P
    if h == 0:
        return ec_double(a) if r == 0 else None
    h2, h3 = h * h % P, h * h * h % P
    u1h2 = u1 * h2 % P
    x3 = (r * r - h3 - 2 * u1h2) % P
    y3 = (r * (u1h2 - x3) - s1 * h3) % P
    return x3, y3, h * z1 * z2 % P


def ec_add_mixed(a: Point, b: AffinePoint) -> Point:
    if b is None:
        return a
    if a is None:
        return b[0], b[1], 1
    x1, y1, z1 = a
    x2, y2 = b
    z1s = z1 * z1 % P
    u2, s2 = x2 * z1s % P, y2 * z1s % P
    h, r0 = (u2 - x1) % P, (s2 - y1) % P
    if h == 0:
        return ec_double(a) if r0 == 0 else None
    hh = h * h % P
    i, j = 4 * hh % P, h * (4 * hh % P) % P
    r = 2 * r0 % P
    v = x1 * i % P
    x3 = (r * r - j - 2 * v) % P
    y3 = (r * (v - x3) - 2 * y1 * j) % P
    z3 = ((z1 + h) * (z1 + h) - z1s - hh) % P
    return x3, y3, z3


def batch_normalize(points: list[Point]) -> list[AffinePoint]:
    result: list[AffinePoint] = [None] * len(points)
    indices = [i for i, point in enumerate(points) if point is not None]
    if not indices:
        return result
    prefix = [1] * len(indices)
    for j in range(1, len(indices)):
        prefix[j] = prefix[j - 1] * points[indices[j - 1]][2] % P  # type: ignore[index]
    inverse = inv(prefix[-1] * points[indices[-1]][2] % P, P)  # type: ignore[index]
    for j in range(len(indices) - 1, -1, -1):
        idx = indices[j]
        x, y, z = points[idx]  # type: ignore[misc]
        zinv = inverse if j == 0 else inverse * prefix[j] % P
        if j:
            inverse = inverse * z % P
        z2 = zinv * zinv % P
        result[idx] = (x * z2 % P, y * z2 * zinv % P)
    return result


def ec_scalar(scalar: int, point: AffinePoint = (GX, GY)) -> Point:
    if point is None or scalar % N == 0:
        return None
    result: Point = None
    for bit in bin(scalar % N)[2:]:
        result = ec_double(result)
        if bit == "1":
            result = ec_add_mixed(result, point)
    return result


def ec_affine(point: Point) -> AffinePoint:
    return batch_normalize([point])[0]


def ec_on_curve(point: AffinePoint) -> bool:
    if point is None:
        return True
    x, y = point
    return 0 <= x < P and 0 <= y < P and (y * y - x * x * x - 7) % P == 0


def ec_canonical_x(point: AffinePoint) -> int:
    if point is None:
        raise ValueError("cannot canonicalize the point at infinity")
    x = point[0]
    bx = BETA * x % P
    return min(x, bx, (-x - bx) % P)


class FixedBaseTable:
    def __init__(self, point: AffinePoint, width: int = 8):
        if point is None or not ec_on_curve(point):
            raise ValueError("invalid fixed-base point")
        if not 2 <= width <= 12:
            raise ValueError("window width must be in [2, 12]")
        self.width = width
        self.windows = (256 + width - 1) // width
        self.table: list[list[AffinePoint]] = []
        all_jacobian: list[Point] = []
        base: Point = (point[0], point[1], 1)
        for _ in range(self.windows):
            current: Point = None
            rows: list[Point] = []
            for _ in range((1 << width) - 1):
                current = ec_add(current, base)
                rows.append(current)
            all_jacobian.extend(rows)
            for _ in range(width):
                base = ec_double(base)
        normalized = batch_normalize(all_jacobian)
        row_size = (1 << width) - 1
        for i in range(self.windows):
            self.table.append(normalized[i * row_size:(i + 1) * row_size])

    def multiply(self, scalar: int) -> Point:
        result: Point = None
        mask = (1 << self.width) - 1
        for i in range(self.windows):
            digit = (scalar >> (i * self.width)) & mask
            if digit:
                result = ec_add_mixed(result, self.table[i][digit - 1])
        return result


_G_TABLES: dict[int, FixedBaseTable] = {}


def secp256k1_public(scalar: int, width: int = 8) -> AffinePoint:
    """Evaluate [scalar]G with a process-local fixed-window table."""
    table = _G_TABLES.get(width)
    if table is None:
        table = FixedBaseTable((GX, GY), width)
        _G_TABLES[width] = table
    return ec_affine(table.multiply(scalar % N))


def ec_quotient_ok(group: Subgroup, aux: AffinePoint, residue: int, table: Optional[FixedBaseTable] = None) -> bool:
    base = ec_affine(table.multiply(pow(group.h, residue % group.q, group.modulus))) if table else ec_affine(ec_scalar(pow(group.h, residue % group.q, group.modulus)))
    return base is not None and aux is not None and ec_canonical_x(base) == ec_canonical_x(aux)


def ec_lift(group: Subgroup, aux: AffinePoint, residue: int) -> Optional[int]:
    if not ec_quotient_ok(group, aux, residue):
        return None
    for j in range(6):
        candidate = residue % group.q + j * group.q
        if ec_affine(ec_scalar(pow(group.h, candidate, group.modulus))) == aux:
            return candidate
    return None


@dataclass
class Walk:
    worker: int
    number: int
    base: int
    seed_exponent: int
    exponent: int
    value: int
    steps: int = 0


def initial_walk(seed: str, group: Subgroup, observation: int, worker: int, number: int,
                 mode: str = "field") -> Walk:
    e = derive_int(seed, f"walk/{worker}/{number}", group.order)
    base = number % 2
    # Field walks store h^e * observation^base.  EC walks store only u=h^e;
    # their displayed point is [u]G or [u]aux, respectively.
    value = pow(group.h, e, group.modulus)
    if base and mode == "field":
        value = value * observation % group.modulus
    return Walk(worker, number, base, e, e, value)


def canonical_for_walk(mode: str, group: Subgroup, value: int, base: int,
                       aux: AffinePoint, tables: list[FixedBaseTable]) -> tuple[int, AffinePoint]:
    if mode == "field":
        return group.canonical(value), None
    base_point = (GX, GY) if base == 0 else aux
    jacobian = tables[base].multiply(value) if tables else ec_scalar(value, base_point)
    point = ec_affine(jacobian)
    return ec_canonical_x(point), point


def advance_with_point(group: Subgroup, walk: Walk, canonical: int, point: AffinePoint,
                       steps: list[int], multipliers: list[int], dp_bits: int) -> Optional[dict[str, Any]]:
    record = None
    if canonical & ((1 << dp_bits) - 1) == 0:
        record = {
            "worker": walk.worker,
            "walk": walk.number,
            "base": walk.base,
            "seed_exponent": walk.seed_exponent,
            "exponent": walk.exponent,
            "steps": walk.steps,
            "value": walk.value,
            "canonical": canonical,
        }
        if point is not None:
            record["point"] = {"x": point[0], "y": point[1]}
    index = branch_index(canonical, len(steps))
    step = steps[index]
    walk.exponent = (walk.exponent + step) % group.order
    walk.value = walk.value * multipliers[index] % group.modulus
    walk.steps += 1
    return record


def advance_walk(mode: str, group: Subgroup, observation: int, walk: Walk,
                 steps: list[int], multipliers: list[int], dp_bits: int,
                 aux: AffinePoint, tables: list[FixedBaseTable]) -> Optional[dict[str, Any]]:
    canonical, point = canonical_for_walk(mode, group, walk.value, walk.base, aux, tables)
    return advance_with_point(group, walk, canonical, point, steps, multipliers, dp_bits)


def collision_residue(group: Subgroup, first: dict[str, Any], second: dict[str, Any]) -> int:
    if first["canonical"] != second["canonical"] or first["base"] == second["base"]:
        raise ValueError("records are not a cross-base canonical collision")
    e0, e1 = (first, second) if first["base"] == 0 else (second, first)
    return (e0["exponent"] - e1["exponent"]) % group.q


def run_worker(worker_id: int, worker_count: int, walks_total: int, mode: str,
               params: dict[str, Any], seed: str, dp_bits: int, max_steps: int,
               window: int, output: Any, stop: Any) -> None:
    group = Subgroup(params["modulus"], params["generator"], params["q"])
    observation = params.get("observation", 1)
    aux = None
    if mode == "ec":
        aux = (params["auxiliary_point"]["x"], params["auxiliary_point"]["y"])
    steps = params["step_sizes"]
    multipliers = [pow(group.h, s, group.modulus) for s in steps]
    tables: list[FixedBaseTable] = []
    if mode == "ec":
        tables = [FixedBaseTable((GX, GY), window), FixedBaseTable(aux, window)]
    local_count = walks_total // worker_count + (1 if worker_id < walks_total % worker_count else 0)
    walks = [initial_walk(seed, group, observation, worker_id, worker_id * local_count + j, mode)
             for j in range(local_count)]
    # Renumber globally so bases remain balanced across worker boundaries.
    for j, walk in enumerate(walks):
        global_number = worker_id + j * worker_count
        if global_number != walk.number:
            walks[j] = initial_walk(seed, group, observation, worker_id, global_number, mode)
    budget = max_steps // worker_count + (1 if worker_id < max_steps % worker_count else 0)
    done = 0
    while done < budget and not stop.is_set() and walks:
        points: list[AffinePoint] = [None] * len(walks)
        if mode == "ec":
            # One batch inversion per worker round, rather than one per walk.
            points = batch_normalize([tables[walk.base].multiply(walk.value) for walk in walks])
        for walk, point in zip(walks, points):
            if mode == "field":
                record = advance_walk(mode, group, observation, walk, steps, multipliers,
                                      dp_bits, aux, tables)
            else:
                record = advance_with_point(group, walk, ec_canonical_x(point), point,
                                            steps, multipliers, dp_bits)
            if record is not None:
                output.put({"type": "dp", "record": record})
        done += 1
        if done % 256 == 0:
            output.put({"type": "progress", "worker": worker_id, "rounds": 256})
    output.put({"type": "done", "worker": worker_id, "rounds": done % 256})


def recover(mode: str, group: Subgroup, observation: int, aux: AffinePoint,
            workers: int, walks: int, dp_bits: int, max_steps: int, seed: str,
            window: int, output_path: Path) -> dict[str, Any]:
    group.validate()
    if mode == "field":
        if not 0 < observation < group.modulus or pow(observation, group.order, group.modulus) != 1:
            raise ValueError("observation is not in the expected subgroup")
    elif not ec_on_curve(aux) or aux is None:
        raise ValueError("auxiliary secp256k1 point is invalid")
    if workers < 1 or walks < 2 or max_steps < 1 or not 0 <= dp_bits <= 40:
        raise ValueError("invalid workers, walks, DP bits, or step budget")
    steps = make_step_sizes(seed, group.order)
    params = group.parameters(observation, steps, dp_bits, mode, aux)
    started = time.monotonic()
    table: dict[int, dict[str, Any]] = {}
    context = mp.get_context("spawn")
    queue_out = context.Queue()
    stop = context.Event()
    processes = [context.Process(target=run_worker,
                                 args=(i, workers, walks, mode, params, seed, dp_bits,
                                       max_steps, window, queue_out, stop))
                 for i in range(workers)]
    for process in processes:
        process.start()
    finished, rounds, result = 0, 0, None
    try:
        while finished < workers and result is None:
            try:
                message = queue_out.get(timeout=0.5)
            except queue.Empty:
                if not any(process.is_alive() for process in processes):
                    break
                continue
            if message["type"] == "progress":
                rounds += message["rounds"]
                continue
            if message["type"] == "done":
                finished += 1
                rounds += message["rounds"]
                continue
            record = message["record"]
            previous = table.get(record["canonical"])
            if previous is None:
                table[record["canonical"]] = record
            elif previous["base"] != record["base"]:
                residue = collision_residue(group, previous, record)
                full = group.lift(observation, residue) if mode == "field" else ec_lift(group, aux, residue)
                if full is not None:
                    result = {
                        "version": 1,
                        "parameters": params,
                        "seed": seed,
                        "distinguished_points": [previous, record],
                        "collision": {"residue": residue, "full_residue": full},
                        "stats": {"worker_rounds_at_detection": rounds, "stored_distinguished_points": len(table)},
                    }
                    stop.set()
    finally:
        stop.set()
        for process in processes:
            process.join(timeout=2)
            if process.is_alive():
                process.terminate()
        for process in processes:
            process.join()
    if result is None:
        result = {
            "version": 1,
            "parameters": params,
            "seed": seed,
            "status": "not_found_within_budget",
            "stats": {"worker_rounds": rounds, "stored_distinguished_points": len(table)},
        }
    else:
        result["status"] = "recovered"
    result["stats"]["elapsed_seconds"] = time.monotonic() - started
    output_path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result


def replay_record(group: Subgroup, params: dict[str, Any], record: dict[str, Any],
                  mode: str, aux: AffinePoint) -> bool:
    observation = params.get("observation", 1)
    steps = params["step_sizes"]
    multipliers = [pow(group.h, s, group.modulus) for s in steps]
    walk = Walk(record["worker"], record["walk"], record["base"], record["seed_exponent"],
                record["seed_exponent"], pow(group.h, record["seed_exponent"], group.modulus))
    if walk.base and mode == "field":
        walk.value = walk.value * observation % group.modulus
    tables: list[FixedBaseTable] = []
    if mode == "ec":
        tables = [FixedBaseTable((GX, GY)), FixedBaseTable(aux)]
    for _ in range(record["steps"]):
        canonical, _ = canonical_for_walk(mode, group, walk.value, walk.base, aux, tables)
        index = branch_index(canonical, len(steps))
        walk.exponent = (walk.exponent + steps[index]) % group.order
        walk.value = walk.value * multipliers[index] % group.modulus
    if walk.exponent != record["exponent"] or walk.value != record["value"]:
        return False
    canonical, point = canonical_for_walk(mode, group, walk.value, walk.base, aux, tables)
    if canonical != record["canonical"]:
        return False
    if mode == "ec" and "point" in record:
        return point == (record["point"]["x"], record["point"]["y"])
    return True


def verify_transcript(path: Path, replay: bool = False) -> dict[str, Any]:
    data = json.loads(path.read_text(encoding="utf-8"))
    params = data["parameters"]
    mode = params["mode"]
    group = Subgroup(params["modulus"], params["generator"], params["q"])
    group.validate()
    if params["d"] != group.d or params["h"] != group.h or params["zeta"] != group.zeta:
        raise ValueError("transcript subgroup parameters are inconsistent")
    if make_step_sizes(data["seed"], group.order) != params["step_sizes"]:
        raise ValueError("transcript step table does not match its seed")
    observation = params.get("observation", 1)
    aux = None
    if mode == "ec":
        aux = (params["auxiliary_point"]["x"], params["auxiliary_point"]["y"])
        if not ec_on_curve(aux):
            raise ValueError("transcript auxiliary point is invalid")
    records = data["distinguished_points"]
    if len(records) != 2:
        raise ValueError("collision transcript must contain exactly two DP records")
    for record in records:
        expected = pow(group.h, record["exponent"], group.modulus)
        if record["base"] and mode == "field":
            expected = expected * record["base"] * observation % group.modulus
        if expected != record["value"]:
            raise ValueError("DP endpoint value does not match its exponent")
        canonical, point = canonical_for_walk(mode, group, record["value"], record["base"], aux, [])
        if canonical != record["canonical"]:
            raise ValueError("DP canonical value is invalid")
        if canonical & ((1 << params["dp_bits"]) - 1) != 0:
            raise ValueError("DP record fails the distinguished-point rule")
        if mode == "ec" and "point" in record and point != (record["point"]["x"], record["point"]["y"]):
            raise ValueError("DP point is invalid")
    residue = collision_residue(group, records[0], records[1])
    full = group.lift(observation, residue) if mode == "field" else ec_lift(group, aux, residue)
    if full is None or data["collision"]["residue"] != residue or data["collision"]["full_residue"] != full:
        raise ValueError("collision residue or lift is invalid")
    replayed = False
    if replay:
        replayed = all(replay_record(group, params, record, mode, aux) for record in records)
        if not replayed:
            raise ValueError("walk replay failed")
    return {
        "valid": True,
        "mode": mode,
        "residue_mod_q": residue,
        "full_residue_mod_6q": full,
        "path_replayed": replayed,
        "verification_scope": "endpoints plus complete walk replay" if replayed else "mathematical endpoints and collision; paths not replayed",
    }


def toy_exhaustive() -> dict[str, Any]:
    group = Subgroup(397, 7, 11)
    group.validate()
    lookup = {pow(group.h, e, 397): e for e in range(66)}
    if len(lookup) != 66:
        raise AssertionError("toy lookup table is not injective")
    # The prediction function deliberately receives only the observation.
    def predict(observation: int) -> int:
        return lookup[observation]
    matches = 0
    for x in range(396):
        k = pow(7, x, 397)
        observation = pow(k, 6, 397)
        predicted = predict(observation)
        candidates = [i for i in range(396) if predict(pow(pow(7, i, 397), 6, 397)) == predicted]
        if predicted != x % 66 or len(candidates) != 6 or x not in candidates:
            raise AssertionError(f"toy exhaustive check failed at index {x}")
        matches += 1
    return {"indices_checked": matches, "lookup_entries": len(lookup), "candidates_per_observation": 6}


def verify_paper() -> dict[str, Any]:
    if S * Q57 * Q67 * Q108 != N - 1:
        raise AssertionError("published factorization of n - 1 failed")
    k = int.from_bytes(hashlib.sha256(BENCHMARK_LABEL).digest(), "big") % N
    group67 = Subgroup(N, 7, Q67)
    group57 = Subgroup(N, 7, Q57)
    group67.validate()
    group57.validate()
    obs67, obs57 = group67.observation(k), group57.observation(k)
    full67, full57 = group67.lift(obs67, PAPER_X67), group57.lift(obs57, PAPER_X57)
    if full67 is None or full57 is None:
        raise AssertionError("published q57/q67 quotient residue failed verification")
    ds = (N - 1) // S
    hs = pow(7, ds, N)
    obss = pow(k, ds, N)
    if pow(hs, PAPER_XS, N) != obss:
        raise AssertionError("published S residue is not a full residue modulo S")
    x148, modulus148 = crt([PAPER_XS, PAPER_X57, PAPER_X67], [S, Q57, Q67])
    if x148 != PAPER_X148:
        raise AssertionError("published CRT value failed independent recomputation")
    left, right = pow(k, Q108, N), pow(7, Q108 * x148, N)
    if left != right or left != PAPER_KQ108:
        raise AssertionError("published q108 power certificate failed")
    # Scalar equality also proves equality of the corresponding secp256k1 points.
    aux67 = ec_affine(ec_scalar(obs67))
    lifted67 = ec_affine(ec_scalar(pow(group67.h, full67, N)))
    if aux67 != lifted67:
        raise AssertionError("secp256k1 auxiliary-point lift failed")
    return {
        "benchmark_k": hex(k),
        "factorization_verified": True,
        "S": {"full_residue_mod_S": PAPER_XS, "verified": True},
        "q57": {"residue_mod_q57": PAPER_X57, "full_residue_mod_6q57": full57, "verified": True},
        "q67": {"residue_mod_q67": PAPER_X67, "full_residue_mod_6q67": full67, "verified": True},
        "CRT": {"modulus": modulus148, "modulus_bits": modulus148.bit_length(),
                "residue": x148, "matches_paper": True, "q108_power_certificate": True},
        "scope": "This verifies the published 147.9245-bit partial logarithm, not recovery of all 256 key bits.",
    }


def parse_int(value: str) -> int:
    return int(value, 0)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("self-test", help="run exhaustive toy and secp256k1 arithmetic checks")
    sub.add_parser("verify-paper", help="verify the paper's published subgroup residues and CRT")
    verify = sub.add_parser("verify-transcript", help="verify a collision transcript")
    verify.add_argument("path", type=Path)
    verify.add_argument("--replay", action="store_true", help="also replay every walk step")
    for name in ("recover-field", "recover-ec"):
        rec = sub.add_parser(name, help=f"run {name.split('-')[1]} distinguished-point recovery")
        rec.add_argument("--modulus", type=parse_int, default=N)
        rec.add_argument("--generator", type=parse_int, default=7)
        rec.add_argument("--q", type=parse_int, default=Q67)
        if name == "recover-field":
            rec.add_argument("--observation", type=parse_int, required=True, help="k^d mod n")
        else:
            rec.add_argument("--aux-x", type=parse_int, required=True)
            rec.add_argument("--aux-y", type=parse_int, required=True)
        rec.add_argument("--workers", type=int, default=max(1, min(4, os.cpu_count() or 1)))
        rec.add_argument("--walks", type=int, default=64)
        rec.add_argument("--dp-bits", type=int, default=20)
        rec.add_argument("--max-steps", type=int, default=1_000_000, help="total worker rounds; each round advances every walk")
        rec.add_argument("--seed", default="cheon-recovery-v1")
        rec.add_argument("--window", type=int, default=8, help="EC fixed-base window width")
        rec.add_argument("--output", type=Path, default=Path("collision-transcript.json"))
    return parser


def self_test() -> dict[str, Any]:
    toy = toy_exhaustive()
    if (BETA * BETA + BETA + 1) % P != 0:
        raise AssertionError("bad GLV beta")
    for scalar in (0, 1, 2, 3, 7, N - 1, N, N + 1, int.from_bytes(hashlib.sha256(b"fixed-table").digest(), "big")):
        point = ec_affine(ec_scalar(scalar))
        table = FixedBaseTable((GX, GY), 4)
        if ec_affine(table.multiply(scalar % N)) != point:
            raise AssertionError(f"fixed-base scalar multiplication failed for {scalar}")
    # A short real search produces a transcript whose endpoints and paths are checked.
    group = Subgroup(397, 7, 11)
    x = 321
    k = pow(7, x, 397)
    observation = group.observation(k)
    path = Path("toy-collision-transcript.json")
    result = recover("field", group, observation, None, workers=1, walks=4, dp_bits=0,
                     max_steps=1000, seed="self-test", window=4, output_path=path)
    if result["status"] != "recovered" or result["collision"]["full_residue"] != x % 66:
        raise AssertionError("toy collision recovery failed")
    checked = verify_transcript(path, replay=True)
    return {"toy_exhaustive": toy, "secp256k1_fixed_base": "passed", "toy_transcript": checked}


def main() -> None:
    args = build_parser().parse_args()
    if args.command == "self-test":
        result = self_test()
    elif args.command == "verify-paper":
        result = verify_paper()
    elif args.command == "verify-transcript":
        result = verify_transcript(args.path, args.replay)
    else:
        group = Subgroup(args.modulus, args.generator, args.q)
        mode = "field" if args.command == "recover-field" else "ec"
        observation = args.observation if mode == "field" else 1
        aux = None if mode == "ec" else (args.aux_x, args.aux_y)
        result = recover(mode, group, observation, aux, args.workers, args.walks,
                         args.dp_bits, args.max_steps, args.seed, args.window, args.output)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
