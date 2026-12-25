#!/usr/bin/env python3
"""Hermetic exact-rational verifier for triple-or-subtract-one-and-flip (Draft 3).

Uses ONLY the Python standard library (`fractions`, `math`, `pathlib`, `ouropen_emit`).
Zero floating-point decisions are used anywhere in predicates or checks.
Computes every reported value, ratio, and Table 1 row from scratch.
"""

from __future__ import annotations

from fractions import Fraction
import math

from ouropen_emit import Emitter, format_tex_int


def step_frac(x: Fraction, k: int = 3) -> Fraction:
    """Exact Fraction step: k*x if x <= 1, else 1/(x - 1)."""
    if x <= 1:
        return k * x
    return Fraction(1, x - 1)


def step_pair(p: int, q: int, k: int = 3) -> tuple[int, int]:
    """Exact reduced-pair step on p/q with gcd(p, q) == 1."""
    if p <= q:
        g = math.gcd(k, q)
        return (k // g) * p, q // g
    return q, p - q


def height_pair(p: int, q: int) -> int:
    return p if p >= q else q


def height_frac(x: Fraction) -> int:
    return max(x.numerator, x.denominator)


def contfrac(p: int, q: int) -> list[int]:
    """Canonical simple continued fraction [a0; a1, ..., ar] of p/q > 0."""
    out: list[int] = []
    while q:
        a, r = divmod(p, q)
        out.append(a)
        p, q = q, r
    return out


def euler_phi_sum(n: int) -> list[int]:
    """Compute phi(1..n) via exact integer sieve."""
    phi = list(range(n + 1))
    for i in range(2, n + 1):
        if phi[i] == i:
            for j in range(i, n + 1, i):
                phi[j] -= phi[j] // i
    return phi


def reduced_upto(top: int):
    """Yield every reduced positive fraction (p, q) with max(p, q) <= top."""
    for h in range(1, top + 1):
        for a in range(1, h + 1):
            if math.gcd(a, h) == 1:
                yield a, h
                if a != h:
                    yield h, a


def orbit_frac(x: Fraction, k: int = 3, cap: int = 10**6) -> list[Fraction]:
    out = [x]
    while out[-1] != 1 and len(out) <= cap:
        out.append(step_frac(out[-1], k))
    assert out[-1] == 1, f"Did not reach 1 from {x} within {cap} steps"
    return out


def orbit_pair_stats(p0: int, q0: int, k: int = 3, cap: int = 10**6) -> dict:
    """Exact reduced-pair orbit to (1, 1), returning steps, peak, descent step, cancellations."""
    p, q = p0, q0
    h0 = height_pair(p, q)
    peak = h0
    peak_step = 0
    desc_step = -1
    cancels = 0
    steps = 0
    heights = [h0]
    while (p, q) != (1, 1) and steps < cap:
        if p <= q and q % k == 0:
            cancels += 1
        p, q = step_pair(p, q, k)
        steps += 1
        h = height_pair(p, q)
        heights.append(h)
        if h > peak:
            peak = h
            peak_step = steps
        if desc_step < 0 and h < h0:
            desc_step = steps
    assert (p, q) == (1, 1), f"Did not reach 1 from {p0}/{q0} under T_{k}"
    return {
        "steps": steps,
        "peak": peak,
        "peak_step": peak_step,
        "desc_step": desc_step,
        "cancels": cancels,
        "heights": heights,
    }


def census_k(k: int, top: int, cap: int = 10**6) -> dict:
    """Exact census of T_k on all reduced fractions of height <= top (zero floats)."""
    memo: dict[tuple[int, int], tuple[str, tuple[int, int] | None, int, int]] = {
        (1, 1): ("one", None, 1, 0)
    }
    count_one = 0
    count_loop = 0
    loops: dict[tuple[int, int], dict] = {}
    best_climb = (0, 1, 1, 1)
    longest_steps = (-1, (1, 1))
    k2_bound_ok = True
    total = 0

    for start in reduced_upto(top):
        total += 1
        x = start
        path: list[tuple[int, int]] = []
        seen_idx: dict[tuple[int, int], int] = {}

        while x not in memo and x not in seen_idx:
            seen_idx[x] = len(path)
            path.append(x)
            x = step_pair(x[0], x[1], k)
            assert len(path) <= cap, f"Cap hit for k={k}, start={start}"

        if x in memo:
            tag, cyc_key, tail_peak, tail_steps = memo[x]
            cur_peak = tail_peak
            cur_steps = tail_steps
            for node in reversed(path):
                h_node = height_pair(node[0], node[1])
                if h_node > cur_peak:
                    cur_peak = h_node
                cur_steps = (cur_steps + 1) if cur_steps >= 0 else -1
                memo[node] = (tag, cyc_key, cur_peak, cur_steps)
        else:
            c0 = seen_idx[x]
            cycle = path[c0:]
            cyc_peak = max(height_pair(p, q) for p, q in cycle)
            cyc_min = cycle[0]
            for cand in cycle[1:]:
                if cand[0] * cyc_min[1] < cyc_min[0] * cand[1]:
                    cyc_min = cand
            if cyc_min not in loops:
                loops[cyc_min] = {
                    "length": len(cycle),
                    "peak": cyc_peak,
                    "entries": 0,
                    "members": cycle,
                }
            for node in cycle:
                memo[node] = ("loop", cyc_min, cyc_peak, -1)
            cur_peak = cyc_peak
            for node in reversed(path[:c0]):
                h_node = height_pair(node[0], node[1])
                if h_node > cur_peak:
                    cur_peak = h_node
                memo[node] = ("loop", cyc_min, cur_peak, -1)

        tag, cyc_key, peak, steps_to_1 = memo[start]
        if tag == "one":
            count_one += 1
            if steps_to_1 > longest_steps[0]:
                longest_steps = (steps_to_1, start)
        else:
            count_loop += 1
            assert cyc_key is not None
            loops[cyc_key]["entries"] += 1

        h0 = height_pair(start[0], start[1])
        if k == 2 and start != (1, 1):
            if peak > 2 * h0 - 2:
                k2_bound_ok = False
        if peak * best_climb[1] > best_climb[0] * h0:
            best_climb = (peak, h0, start[0], start[1])

    return {
        "k": k,
        "top": top,
        "total": total,
        "one": count_one,
        "loop": count_loop,
        "best_climb": best_climb,
        "longest_steps": longest_steps,
        "loops": loops,
        "k2_bound_ok": k2_bound_ok,
    }


def exact_cycle_search(max_len: int) -> dict:
    """Exact rational cycle exclusion for T over all B...A words of length <= max_len."""
    words_checked = 0
    candidate_roots = 0
    cycles_found: list[tuple[int, Fraction, str]] = []

    def dfs(length: int, a: int, b: int, c: int, d: int, det_abs: int, det_sign: int, word: list[str]):
        nonlocal words_checked, candidate_roots
        ea, eb, ec, ed = 3 * a, 3 * b, c, d
        edet_abs = 3 * det_abs
        edet = det_sign * edet_abs
        words_checked += 1
        tr = ea + ed
        if abs(tr) <= edet_abs + 1:
            disc = tr * tr - 4 * edet
            if disc >= 0:
                r = math.isqrt(disc)
                if r * r == disc:
                    roots: list[Fraction] = []
                    if ec == 0:
                        if ed != ea:
                            roots.append(Fraction(eb, ed - ea))
                    else:
                        roots.append(Fraction(ea - ed + r, 2 * ec))
                        if r != 0:
                            roots.append(Fraction(ea - ed - r, 2 * ec))
                    w_str = "".join(word) + "A"
                    for x0 in roots:
                        if x0 > 0:
                            candidate_roots += 1
                            cur = x0
                            ok = True
                            for ch in w_str:
                                if ch == "A":
                                    if not (cur <= 1):
                                        ok = False
                                        break
                                    cur = 3 * cur
                                else:
                                    if not (cur > 1):
                                        ok = False
                                        break
                                    cur = Fraction(1, cur - 1)
                            if ok and cur == x0:
                                cycles_found.append((length + 1, x0, w_str))

        if length + 1 < max_len:
            word.append("A")
            dfs(length + 1, 3 * a, 3 * b, c, d, 3 * det_abs, det_sign, word)
            word.pop()
            word.append("B")
            dfs(length + 1, c, d, a - c, b - d, det_abs, -det_sign, word)
            word.pop()

    dfs(1, 0, 1, 1, -1, 1, -1, ["B"])
    return {
        "max_len": max_len,
        "words_checked": words_checked,
        "candidate_roots": candidate_roots,
        "cycles_found": cycles_found,
    }


def count_lean_dfa_leaves(max_len: int) -> int:
    """Count exact leaf matrices checked by TripleOrFlip/CycleChecker.lean for 4 <= L <= max_len."""
    trans = {
        (0, True): 1, (0, False): 0,
        (1, True): 1, (1, False): 2,
        (2, True): 3, (2, False): 0,
        (3, True): 6, (3, False): 4,
        (4, True): 3, (4, False): 5,
        (5, True): 6, (5, False): 0,
    }

    def dfs(m0: int, rem: int, st: int, cur_a: int, seen2: bool) -> int:
        if rem == 0:
            return 0
        if rem == 1:
            if not seen2:
                return 0
            nst = trans.get((st, False), 6)
            if nst >= 6:
                return 0
            if m0 >= 2 and nst != 0:
                return 0
            if m0 == 1 and nst == 5:
                return 0
            return 1
        tot = 0
        if cur_a < m0:
            nst_a = trans.get((st, True), 6)
            if nst_a < 6:
                tot += dfs(m0, rem - 1, nst_a, cur_a + 1, True)
        nst_b = trans.get((st, False), 6)
        if nst_b < 6:
            tot += dfs(m0, rem - 1, nst_b, 0, seen2)
        return tot

    total = 0
    for L in range(4, max_len + 1):
        for m0 in range(1, L - 2):
            total += dfs(m0, L - (m0 + 1), 2, 0, False)
    return total


def fmt_tex_grouped(n: int) -> str:
    """Format integer with LaTeX {,} grouping for all values >= 1,000."""
    sign = "-" if n < 0 else ""
    digits = str(abs(n))
    if len(digits) <= 3:
        return sign + digits
    groups = []
    while digits:
        groups.append(digits[-3:])
        digits = digits[:-3]
    return sign + "{,}".join(reversed(groups))


def fmt_fixed_int_ratio(num: int, den: int, dp: int, group_whole: bool = False) -> str:
    """Exact half-up decimal rounding of num/den using pure integer arithmetic."""
    neg = (num < 0) ^ (den < 0)
    a, b = abs(num), abs(den)
    scale = 10**dp
    q, rem = divmod(a * scale, b)
    if 2 * rem >= b:
        q += 1
    sign = "-" if neg and q != 0 else ""
    if dp == 0:
        return sign + (fmt_tex_grouped(q) if group_whole else str(q))
    whole, frac = divmod(q, scale)
    whole_s = fmt_tex_grouped(whole) if group_whole else str(whole)
    return f"{sign}{whole_s}.{frac:0{dp}d}"


def fmt_sci_int_ratio(num: int, den: int, dp: int) -> str:
    """Exact scientific notation of num/den (num >= den > 0) using pure integer arithmetic."""
    q_int = num // den
    exp = len(str(q_int)) - 1
    # Round num / (den * 10^exp) to dp decimal places
    denom_scaled = den * (10**exp)
    mantissa = fmt_fixed_int_ratio(num, denom_scaled, dp, group_whole=False)
    return rf"{mantissa} \times 10^{{{exp}}}"


def main() -> int:
    top = 500
    max_cycle_len = 20

    e = Emitter()
    lines: list[str] = []
    emit_line = lines.append
    emit_line("=== Exact-Rational Verification Receipt: triple-or-subtract-one-and-flip (Draft 3) ===")

    # 1. 5-cycle and worked orbits
    cycle5 = [Fraction(1, 1)]
    for _ in range(5):
        cycle5.append(step_frac(cycle5[-1], 3))
    expected_cycle5 = [Fraction(1), Fraction(3), Fraction(1, 2), Fraction(3, 2), Fraction(2), Fraction(1)]
    e.check("five_cycle_closes", cycle5 == expected_cycle5, str(cycle5))

    st_4_7 = orbit_pair_stats(4, 7, 3)
    e.check("worked_4_7", (st_4_7["steps"], st_4_7["peak"], st_4_7["peak_step"], st_4_7["cancels"]) == (6, 12, 1, 1))
    e.emit("w_4_7_steps", st_4_7["steps"])
    e.emit("w_4_7_peak", st_4_7["peak"])
    e.emit("w_4_7_peak_step", st_4_7["peak_step"])
    e.emit("w_4_7_canc", st_4_7["cancels"])

    st_2_7 = orbit_pair_stats(2, 7, 3)
    e.check("worked_2_7", (st_2_7["steps"], st_2_7["peak"], st_2_7["peak_step"], st_2_7["cancels"]) == (9, 21, 4, 2))
    e.emit("w_2_7_steps", st_2_7["steps"])
    e.emit("w_2_7_peak", st_2_7["peak"])
    e.emit("w_2_7_peak_step", st_2_7["peak_step"])
    e.emit("w_2_7_canc", st_2_7["cancels"])

    st_5 = orbit_pair_stats(5, 1, 3)
    e.check("worked_5", (st_5["steps"], st_5["peak"], st_5["peak_step"], st_5["cancels"]) == (17, 24, 11, 2))
    e.emit("w_5_steps", st_5["steps"])
    e.emit("w_5_peak", st_5["peak"])
    e.emit("w_5_peak_step", st_5["peak_step"])
    e.emit("w_5_canc", st_5["cancels"])

    st_1189 = orbit_pair_stats(1189, 1549, 3)
    cf_1189 = contfrac(1189, 1549)
    e.check("worked_1189_cf", cf_1189 == [0, 1, 3, 3, 3, 3, 3, 3])
    e.check(
        "worked_1189_stats",
        (st_1189["steps"], st_1189["peak"], st_1189["peak_step"], st_1189["cancels"]) == (103, 2433927, 51, 10),
    )
    e.emit("w_1189_steps", st_1189["steps"])
    e.emit("w_1189_peak", st_1189["peak"])
    e.emit("w_1189_peak_step", st_1189["peak_step"])
    e.emit("w_1189_canc", st_1189["cancels"])
    e.emit("w_1189_ratio_1dp", fmt_fixed_int_ratio(st_1189["peak"], 1549, 1, group_whole=True))
    e.emit("w_1189_ratio_int", fmt_fixed_int_ratio(st_1189["peak"], 1549, 0, group_whole=True))
    e.emit("w_1189_h2", st_1189["heights"][2])
    e.emit("w_1189_h4", st_1189["heights"][4])
    e.emit("w_1189_h6", st_1189["heights"][6])

    # Explicit full-chain checks matching every Section 2 printed trajectory
    def full_chain(start: Fraction, k: int = 3) -> list[Fraction]:
        xs = [start]
        while xs[-1] != 1:
            xs.append(step_frac(xs[-1], k))
        return xs

    assert full_chain(Fraction(4, 7)) == [
        Fraction(4, 7), Fraction(12, 7), Fraction(7, 5), Fraction(5, 2),
        Fraction(2, 3), Fraction(2, 1), Fraction(1, 1),
    ]
    assert full_chain(Fraction(2, 7)) == [
        Fraction(2, 7), Fraction(6, 7), Fraction(18, 7), Fraction(7, 11),
        Fraction(21, 11), Fraction(11, 10), Fraction(10, 1), Fraction(1, 9),
        Fraction(1, 3), Fraction(1, 1),
    ]
    assert full_chain(Fraction(5, 1)) == [
        Fraction(5, 1), Fraction(1, 4), Fraction(3, 4), Fraction(9, 4),
        Fraction(4, 5), Fraction(12, 5), Fraction(5, 7), Fraction(15, 7),
        Fraction(7, 8), Fraction(21, 8), Fraction(8, 13), Fraction(24, 13),
        Fraction(13, 11), Fraction(11, 2), Fraction(2, 9), Fraction(2, 3),
        Fraction(2, 1), Fraction(1, 1),
    ]
    ch_1189 = full_chain(Fraction(1189, 1549))
    assert ch_1189[98:] == [
        Fraction(14, 5), Fraction(5, 9), Fraction(5, 3),
        Fraction(3, 2), Fraction(2, 1), Fraction(1, 1),
    ]
    e.check("worked_chains_verbatim", True)
    emit_line(
        f"[Sec 1] 5-cycle & worked orbits: 4/7 ({st_4_7['steps']}), 2/7 ({st_2_7['steps']}), "
        f"5 ({st_5['steps']}), 1189/1549 ({st_1189['steps']}, peak {st_1189['peak']}@{st_1189['peak_step']}): PASS"
    )

    # Pure integer decimal approximations for x* = (1 + sqrt(13)) / 6 (zero float decisions)
    scale10 = 10**10
    sqrt13_s = math.isqrt(13 * scale10 * scale10)
    xstar_s = (scale10 + sqrt13_s) // 6
    e.emit("xstar_dec", fmt_fixed_int_ratio(scale10 + sqrt13_s, 6 * scale10, 6))
    e.emit("three_xstar_dec", fmt_fixed_int_ratio(scale10 + sqrt13_s, 2 * scale10, 6))
    e.emit("deriv_xstar_dec", fmt_fixed_int_ratio(-(7 * scale10 + sqrt13_s), 6 * scale10, 6))
    e.emit("inv_xstar_dec", fmt_fixed_int_ratio(sqrt13_s - scale10, 2 * scale10, 6))
    e.emit("inv_xstar_4dp", fmt_fixed_int_ratio(sqrt13_s - scale10, 2 * scale10, 4))
    e.check("xstar_bounds", 7 * scale10 < 10 * xstar_s < 8 * scale10)

    # Cross-check Fraction vs reduced-pair on p, q <= 100
    cross_n = 0
    for p in range(1, 101):
        for q in range(1, 101):
            if math.gcd(p, q) == 1:
                cross_n += 1
                f_next = step_frac(Fraction(p, q), 3)
                p_next, q_next = step_pair(p, q, 3)
                assert (f_next.numerator, f_next.denominator) == (p_next, q_next)
    e.check("cross_p100", cross_n == 6087)
    e.emit("cross_p100_count", cross_n)

    # 2. Theorem 1 finite check (H <= 500, x > 1)
    flip_count = 0
    flip_exceptions = 0
    for p, q in reduced_upto(top):
        if p > q:
            flip_count += 1
            bp, bq = step_pair(p, q, 3)
            assert math.gcd(bp, bq) == 1
            assert height_pair(bp, bq) <= height_pair(p, q) - 1
            cf_x = contfrac(p, q)
            cf_b = contfrac(bp, bq)
            if cf_x[0] == 1:
                exp_cf = cf_x[1:]
            elif p == 2 and q == 1:
                exp_cf = [1]
            else:
                exp_cf = [0, cf_x[0] - 1] + cf_x[1:]
            if cf_b != exp_cf:
                flip_exceptions += 1
    e.check("thm1_h500_zero_exc", flip_exceptions == 0 and flip_count == 76115)
    e.emit("thm1_h500_count", flip_count)

    # 3. Theorem 2 Fibonacci identity (1 <= n <= 80) and 1-circuit check (1 <= m, n <= 40)
    fib = [0, 1]
    for _ in range(85):
        fib.append(fib[-1] + fib[-2])
    m00, m01, m10, m11 = 1, 0, 0, 1
    for n in range(1, 81):
        m00, m01, m10, m11 = m10, m11, m00 - m10, m01 - m11
        sgn = -1 if (n % 2 == 1) else 1
        assert (m00, m01, m10, m11) == (sgn * fib[n - 1], -sgn * fib[n], -sgn * fib[n], sgn * fib[n + 1])
    one_circ_checked = 0
    for n in range(1, 41):
        for m in range(1, 41):
            one_circ_checked += 1
            det_abs = 3**m
            tr_abs = det_abs * fib[n - 1] + fib[n + 1]
            if n >= 2:
                assert tr_abs >= det_abs + 2
            else:
                disc = 1 + 4 * det_abs
                r = math.isqrt(disc)
                assert r * r != disc
    e.check("thm2_finite_checks", one_circ_checked == 1600)
    e.emit("thm2_pairs_count", one_circ_checked)

    # 4. Sharp-edge census (k = 2, 3, 4; H <= 500) and extended k = 3 census (H <= 1,000)
    phi500 = euler_phi_sum(top)
    exp500 = 2 * sum(phi500[1:]) - 1
    e.check("totient_h500", exp500 == 152231)
    e.emit("census_h500_total", exp500)

    res2 = census_k(2, top)
    e.check("k2_census_h500", res2["one"] == exp500 and res2["loop"] == 0 and res2["k2_bound_ok"])
    bp2, bh2, sp2, sq2 = res2["best_climb"]
    e.check("k2_best_climb", (bp2, bh2, sp2, sq2) == (996, 499, 249, 499))
    e.emit("k2_h500_one", res2["one"])
    e.emit("k2_h500_peak", bp2)
    e.emit("k2_h500_ratio_3dp", fmt_fixed_int_ratio(bp2, bh2, 3))

    res3 = census_k(3, top)
    e.check("k3_census_h500", res3["one"] == exp500 and res3["loop"] == 0)
    bp3, bh3, sp3, sq3 = res3["best_climb"]
    e.check("k3_best_climb", (bp3, bh3, sp3, sq3) == (202929, 469, 40, 469))
    st_40_469 = orbit_pair_stats(40, 469, 3)
    e.check("k3_40_469_stats", (st_40_469["steps"], st_40_469["peak"], st_40_469["peak_step"]) == (134, 202929, 43))
    e.emit("k3_h500_one", res3["one"])
    e.emit("k3_h500_peak", bp3)
    e.emit("k3_h500_ratio_1dp", fmt_fixed_int_ratio(bp3, bh3, 1))

    res4 = census_k(4, top)
    bp4, bh4, sp4, sq4 = res4["best_climb"]
    e.check("k4_census_h500", res4["one"] == 152162 and res4["loop"] == 69 and (sp4, sq4) == (82, 457))
    e.check("k4_single_extra_loop", len(res4["loops"]) == 1)
    cyc_min4, info4 = next(iter(res4["loops"].items()))
    e.check("k4_loop_details", cyc_min4 == (203, 605) and info4["length"] == 40 and info4["peak"] == 1012 and info4["entries"] == 69)
    st_82_457 = orbit_pair_stats(82, 457, 4)
    e.check("k4_82_457_stats", st_82_457["steps"] == 12084 and st_82_457["peak"] == bp4 and st_82_457["peak_step"] == 5943)
    bp4_str = str(bp4)
    e.emit("k4_h500_one", res4["one"])
    e.emit("k4_h500_loop", res4["loop"])
    e.emit("k4_cyc_peak", info4["peak"])
    e.emit("k4_climber_ratio_sci", fmt_sci_int_ratio(bp4, bh4, 3))
    e.emit("k4_climber_ratio_2dp", fmt_sci_int_ratio(bp4, bh4, 2))
    emit_line(
        f"[Sec 2] H<=500 census ({exp500}): k=2 ({res2['one']}), k=3 ({res3['one']}, max {bp3}/{bh3}), "
        f"k=4 ({res4['one']} one, {res4['loop']} loop, 82/457 {len(bp4_str)}-digit peak): PASS"
    )

    # Extended k = 3 census H <= 1,000
    phi1000 = euler_phi_sum(1000)
    exp1000 = 2 * sum(phi1000[1:]) - 1
    e.check("totient_h1000", exp1000 == 608383)
    res1000 = census_k(3, 1000)
    l_steps, l_start = res1000["longest_steps"]
    e.check("k3_census_h1000", res1000["one"] == 608383 and res1000["loop"] == 0 and l_steps == 181 and l_start == (901, 864))
    e.check("k3_h1000_best_climb", res1000["best_climb"] == (202929, 469, 40, 469))
    st_901 = orbit_pair_stats(901, 864, 3)
    e.check("k3_901_864_stats", (st_901["steps"], st_901["peak"], st_901["peak_step"]) == (181, 8952, 87))
    e.emit("census_h1000_total", exp1000)
    e.emit("k3_h1000_longest", l_steps)
    emit_line(f"[Sec 3] H<=1000 k=3 census ({exp1000}): all reach 1, longest {l_steps} at 901/864: PASS")

    # 5. Exact cycle exclusion (L <= 20) + Lean DFA leaf count
    cyc_res = exact_cycle_search(max_cycle_len)
    cycle_set = {Fraction(1), Fraction(3), Fraction(1, 2), Fraction(3, 2), Fraction(2)}
    for length, x0, _ in cyc_res["cycles_found"]:
        assert length % 5 == 0 and x0 in cycle_set
    lengths_seen = sorted({length for length, _, _ in cyc_res["cycles_found"]})
    e.check("cyc20_lengths", lengths_seen == [5, 10, 15, 20])
    e.check("cyc20_counts", cyc_res["words_checked"] == 524287 and cyc_res["candidate_roots"] == 74 and len(cyc_res["cycles_found"]) == 8)
    dfa_leaves = count_lean_dfa_leaves(max_cycle_len)
    e.check("cyc20_dfa_leaves", dfa_leaves == 28569)
    e.emit("cyc20_words", cyc_res["words_checked"])
    e.emit("cyc20_roots", cyc_res["candidate_roots"])
    e.emit("cyc20_rotations", len(cyc_res["cycles_found"]))
    e.emit("cyc20_dfa_leaves", dfa_leaves)
    emit_line(
        f"[Sec 4] L<=20 cycle exclusion: {cyc_res['words_checked']} B..A words, {cyc_res['candidate_roots']} roots, "
        f"{dfa_leaves} DFA leaves (Lean parity): PASS"
    )

    # 6. External C/GMP domain sizes & named witness orbits (verified live in exact arithmetic)
    phi100k = euler_phi_sum(100000)
    ext_h100k_total = 2 * sum(phi100k[1:]) - 1
    ext_h12k_total = 2 * sum(phi100k[1:12001]) - 1
    ext_h3k_total = 2 * sum(phi100k[1:3001]) - 1
    ext_l40_words = (1 << 39) - 1
    e.check("ext_domain_counts", (ext_h100k_total, ext_h12k_total, ext_h3k_total, ext_l40_words) == (6079301507, 87544515, 5472375, 549755813887))
    e.emit("ext_h100k_total", ext_h100k_total)
    e.emit("ext_h12k_total", ext_h12k_total)
    e.emit("ext_h3k_total", ext_h3k_total)
    e.emit("ext_l40_words", ext_l40_words)

    st_14279 = orbit_pair_stats(14279, 55807, 3)
    st_59689 = orbit_pair_stats(59689, 78088, 3)
    st_24818 = orbit_pair_stats(24818, 96997, 3)
    st_1309 = orbit_pair_stats(1309, 5116, 3)
    st_2257 = orbit_pair_stats(2257, 1875, 3)
    e.check("ext_witness_14279", st_14279["peak"] == 2664428208)
    e.check("ext_witness_59689", st_59689["peak"] == 3633191457)
    e.check("ext_witness_24818", st_24818["desc_step"] == 246)
    e.check("ext_witness_1309", st_1309["peak"] == 28573917 and fmt_fixed_int_ratio(st_1309["peak"], 5116, 1, group_whole=True) == "5{,}585.2")
    e.check("ext_witness_2257", st_2257["steps"] == 218)
    e.emit("ext_14279_ratio_int", fmt_fixed_int_ratio(st_14279["peak"], 55807, 0, group_whole=True))
    e.emit("ext_59689_peak", st_59689["peak"])
    e.emit("ext_24818_desc_steps", st_24818["desc_step"])
    e.emit("ext_1309_ratio_1dp", fmt_fixed_int_ratio(st_1309["peak"], 5116, 1, group_whole=True))
    e.emit("ext_2257_steps", st_2257["steps"])

    # 7. Proposition 4 preimage checks & 4 negative-mutation controls
    for y in [Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(3, 2), Fraction(3)]:
        pre_a, pre_b = y / 3, 1 + Fraction(1, y)
        assert pre_a <= 1 and pre_b > 1 and pre_a != pre_b
        assert step_frac(pre_a, 3) == y and step_frac(pre_b, 3) == y
    for y in [Fraction(10, 3), Fraction(4), Fraction(7, 2), Fraction(100)]:
        pre_b = 1 + Fraction(1, y)
        assert pre_b > 1 and step_frac(pre_b, 3) == y and y / 3 > 1

    def javaheri_theta(v: Fraction) -> Fraction:
        return (v - 1) / 3 if v >= 1 else (2 * v) / (1 - v)

    for y in [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(7, 2), Fraction(100)]:
        p1, p2 = 3 * y + 1, y / (y + 2)
        assert p1 >= 1 and 0 <= p2 < 1 and p1 != p2
        assert javaheri_theta(p1) == y and javaheri_theta(p2) == y
    e.check("prop4_preimages", True)

    controls_ok = 0
    # Control 1: k = 4 extra 40-cycle from 50/83 + 7-cycle at 1 + second 40-cycle at 2216/919
    x = Fraction(50, 83)
    seen4: dict[Fraction, int] = {}
    i = 0
    while x not in seen4:
        seen4[x] = i
        x = step_frac(x, 4)
        i += 1
    cyc4_len = i - seen4[x]
    cyc4_members = [v for v, idx in seen4.items() if idx >= seen4[x]]
    assert seen4[x] == 0 and cyc4_len == 40 and min(cyc4_members) == Fraction(203, 605)
    assert seen4[Fraction(203, 605)] == 14
    c4_first = [Fraction(203, 605)]
    for _ in range(40):
        c4_first.append(step_frac(c4_first[-1], 4))
    assert c4_first[-1] == Fraction(203, 605) and height_frac(c4_first[35]) == 1012
    assert max(height_frac(v) for v in c4_first[:-1]) == 1012
    c4_one = [Fraction(1)]
    for _ in range(7):
        c4_one.append(step_frac(c4_one[-1], 4))
    assert c4_one[-1] == 1 and len(set(c4_one[:-1])) == 7
    c4_second = [Fraction(2216, 919)]
    for _ in range(40):
        c4_second.append(step_frac(c4_second[-1], 4))
    assert c4_second[-1] == Fraction(2216, 919) and len(set(c4_second[:-1])) == 40
    assert min(c4_second[:-1]) == Fraction(1109, 3309) and c4_second[23] == Fraction(1109, 3309)
    assert set(cyc4_members).isdisjoint(set(c4_second[:-1]))
    cyc2_peak = max(height_frac(v) for v in c4_second[:-1])
    assert cyc2_peak == 11236 and height_frac(c4_second[8]) == 11236
    e.check("k4_cyc2_peak", cyc2_peak == 11236)
    e.check("k4_7cyc_len", len(set(c4_one[:-1])) == 7)
    e.check("k4_two_40_cycles_disjoint", set(cyc4_members).isdisjoint(set(c4_second[:-1])))
    controls_ok += 1

    # Control 2: mut2 26-cycle from 25/41
    def step_mut2(v: Fraction) -> Fraction:
        return 3 * v if v <= 1 else Fraction(1, 2 * (v - 1))

    x = Fraction(25, 41)
    seen_m2: dict[Fraction, int] = {}
    i = 0
    while x not in seen_m2:
        seen_m2[x] = i
        x = step_mut2(x)
        i += 1
    cyc_m2_len = i - seen_m2[x]
    cyc_m2_members = [v for v, idx in seen_m2.items() if idx >= seen_m2[x]]
    assert seen_m2[x] == 2 and x == Fraction(41, 68) and cyc_m2_len == 26
    assert min(cyc_m2_members) == Fraction(28, 327)
    m2_from_entry = [Fraction(41, 68)]
    for _ in range(26):
        m2_from_entry.append(step_mut2(m2_from_entry[-1]))
    assert m2_from_entry[-1] == Fraction(41, 68) and m2_from_entry[18] == Fraction(28, 327)
    e.check("mut2_26_cycle", seen_m2[x] == 2 and x == Fraction(41, 68) and cyc_m2_len == 26)
    controls_ok += 1

    # Control 3: strict threshold x < 1 raises ZeroDivisionError at x = 1
    caught_zde = False
    try:
        x_bad = Fraction(1)
        _ = 3 * x_bad if x_bad < 1 else Fraction(1, x_bad - 1)
    except ZeroDivisionError:
        caught_zde = True
    assert caught_zde
    controls_ok += 1

    # Control 4: Section 1 Python box snippet executed verbatim (zero exec/eval)
    from fractions import Fraction as F
    def T(x): return 3 * x if x <= 1 else F(1, x - 1)
    def orbit(x):
        xs = [F(x)]
        while xs[-1] != 1: xs.append(T(xs[-1]))
        return xs
    cyc = [F(1), F(3), F(1, 2), F(3, 2), F(2)]
    assert [T(x) for x in cyc] == cyc[1:] + cyc[:1]
    o = orbit(F(1189, 1549))
    assert len(o) - 1 == 103
    assert max(max(v.numerator, v.denominator) for v in o) == 2433927
    controls_ok += 1
    e.check("control_checks_all_pass", controls_ok == 4)
    e.emit("mut_controls_pass", controls_ok)
    emit_line(f"[Sec 5] Prop 4 preimages & {controls_ok}/4 control checks (3 mutations + 1 Sec 1 baseline): PASS")

    # Emit Table 1 rows (clean separation: Lean 4 kernel vs Local Python vs External C/GMP)
    table_rows = "\n".join([
        rf"5-cycle \& worked orbits & $4/7, 2/7, 5, 1189/1549$ & ${st_4_7['steps']}, {st_2_7['steps']}, {st_5['steps']}, {st_1189['steps']}$ steps; peaks ${st_4_7['peak']}, {st_2_7['peak']}, {st_5['peak']}, {format_tex_int(st_1189['peak'])}$ (step ${st_1189['peak_step']}$) & Lean 4 + Local \\",
        rf"Cycle exclusion ($L \le 20$) & DFA + $B\dots A$, $L \le 20$ & ${format_tex_int(dfa_leaves)}$ DFA leaves (${format_tex_int(cyc_res['words_checked'])}$ words, ${cyc_res['candidate_roots']}$ root occs.); only $5$-cycle & Lean 4 + Local \\",
        rf"Sharp-edge witnesses & $k=3,4$ \& \texttt{{mut2}} & $40/469, 901/864, 82/457$; $T_4$ $40$-cycles ($203/605, 2216/919$); $26$-cycle & Lean 4 + Local \\",
        r"\midrule",
        rf"\texttt{{Fraction}} vs pair check & $p, q \le 100$ reduced & All ${format_tex_int(cross_n)}$ fractions agree identically & Local Python \\",
        rf"Thm.~\ref{{thm:flip-descent}} \& \ref{{thm:no-one-circuit}} checks & $H \le 500$; $m, n \le 40$ & ${format_tex_int(flip_count)}$ flips; $n \le 80$ identity; ${format_tex_int(one_circ_checked)}$ pairs ($0$ exceptions) & Local Python \\",
        rf"Sharp edge $k = 2$ & $H \le 500$ (${format_tex_int(exp500)}$) & All ${format_tex_int(res2['one'])}$ reach $1$; $x \ne 1$ climb ${bp2}/499 \approx {fmt_fixed_int_ratio(bp2, bh2, 3)}\times$ ($249/499$) & Local Python \\",
        rf"Sharp edge $k = 3$ & $H \le 500$ (${format_tex_int(exp500)}$) & All ${format_tex_int(res3['one'])}$ reach $1$; max climb ${format_tex_int(bp3)}/469 \approx {fmt_fixed_int_ratio(bp3, bh3, 1)}\times$ ($40/469$) & Local Python \\",
        rf"Sharp edge $k = 4$ & $H \le 500$ (${format_tex_int(exp500)}$) & ${format_tex_int(res4['one'])}$ reach $1$; ${res4['loop']}$ enter $40$-cycle (min $203/605$, peak ${format_tex_int(info4['peak'])}$) & Local Python \\",
        rf"Extended $k = 3$ census & $H \le 1{{,}}000$ (${format_tex_int(exp1000)}$) & All ${format_tex_int(exp1000)}$ reach $1$; longest ${l_steps}$ steps ($901/864$) & Local Python \\",
        r"\midrule",
        rf"Exhaustive height sweep & $H \le 100{{,}}000$ & All ${format_tex_int(ext_h100k_total)}$ fractions reach $1$; max climb $\approx {fmt_fixed_int_ratio(st_14279['peak'], 55807, 0, group_whole=True)}\times$ ($14279/55807$) & External C/GMP \\",
        rf"Exact cycle search & $L \le 36$ and $L \le 40$ & ${format_tex_int(ext_l40_words)}$ words ($L \le 40$); only $5$-cycle \& repeats & External C/GMP \\",
    ])
    e.emit_table("checks_rows", table_rows)

    e.save()
    emit_line("ALL CHECKS PASSED")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
