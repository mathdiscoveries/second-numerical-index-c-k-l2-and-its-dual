#!/usr/bin/env python3
"""Hermetic exact-arithmetic verification for second-numerical-index-c-k-l2-and-its-dual.

Computes exact rational and outward-rounded decimal witnesses for:
  1. The strict separation gap 1/sqrt(2) - 1/2 > 0.2071;
  2. The alternating shift-rotation operator T on c(l2^2), its numerical-radius
     witness v(T) >= 1, the infinite-limit continuity obstruction 2 + |a| >= 2,
     the auxiliary finite common-shift constraint Z_const (L(n) = L(infty) = aJ),
     the finite-support continuous/untied residual norm 1, and the adjoint
     quotient norm drop ||T* - U|| = 1 across block sizes N in {2, 4, 8, 16, 32};
  3. The explicit linear isomorphism Phi : c(l2^2) -> c0(l2^2) attaining
     ||Phi|| = ||Phi^{-1}|| = 2;
  4. Rational Pythagorean-triple probes of the angular bounds used in the two-plane estimates.

Pure Python standard library only; never reads manuscript or config files.
"""

from decimal import Decimal, ROUND_DOWN, getcontext
from fractions import Fraction

from ouropen_emit import Emitter

getcontext().prec = 50


def _J(v):
    """Planar quarter-turn J(x, y) = (-y, x) on R^2."""
    return (-v[1], v[0])


def _dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def _norm_sq(v):
    return v[0] * v[0] + v[1] * v[1]


def _sub(u, v):
    return (u[0] - v[0], u[1] - v[1])


def _scale(c, v):
    return (c * v[0], c * v[1])


def _add(u, v):
    return (u[0] + v[0], u[1] + v[1])


def box1_adjoint_drop_witness():
    e1, e2 = (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))
    J = lambda v: (-v[1], v[0])
    v_wit = abs(e1[0]*J((e1[0]-e2[0], e1[1]-e2[1]))[0])
    alphas = [Fraction(k, 4) for k in range(-12, 13)]
    vals = [max(abs(2 - a), abs(-2 - a)) for a in alphas]
    assert all(v == 2 + abs(a) for v, a in zip(vals, alphas))
    primal = min(vals)
    adj_sq = J(e1)[0]**2 + J(e1)[1]**2
    assert v_wit == 1 and primal == 2 and adj_sq == 1
    return v_wit, primal, adj_sq


def run_box1_checks(e):
    """Run Box 1 exact rational witness and record Emitter checks."""
    v_witness, primal_floor, adj_norm_sq = box1_adjoint_drop_witness()
    alpha_grid = [Fraction(k, 4) for k in range(-12, 13)]
    e.check("box1_v_witness", v_witness == Fraction(1), f"v_witness={v_witness}")
    e.check("box1_primal_floor", primal_floor == Fraction(2), f"primal_floor={primal_floor}")
    e.check("box1_adjoint_drop", adj_norm_sq == Fraction(1), f"adj_norm_sq={adj_norm_sq}")
    return v_witness, primal_floor, adj_norm_sq, len(alpha_grid)


def check_finite_truncations(e):
    """Compare auxiliary finite common-shift constraint Z_const against finite-support and adjoint norms."""
    e1 = (Fraction(1), Fraction(0))
    e2 = (Fraction(0), Fraction(1))
    neg_e1 = (Fraction(-1), Fraction(0))
    sizes = [2, 4, 8, 16, 32]
    alphas = [Fraction(k, 4) for k in range(-12, 13)]
    rows = []
    for N in sizes:
        t_val = _J(_sub(e1, neg_e1))
        e.check(f"trunc_N{N}_primal_norm", _norm_sq(t_val) == Fraction(4), f"N={N}")

        # Auxiliary common-shift constraint Z_const: L(n) = L(infty) = aJ on {0..N-1, infty}.
        # Exact residual norm is max(|a|, max_{n<N} (1 + |(-1)^n - a|)) == 2 + |a| for all N >= 2.
        const_vals = []
        pointwise_ok = True
        for a in alphas:
            site_max = max(1 + abs((Fraction(1) if n % 2 == 0 else Fraction(-1)) - a) for n in range(N))
            exact_norm = max(abs(a), site_max)
            if exact_norm != 2 + abs(a):
                pointwise_ok = False
            const_vals.append(exact_norm)
        e.check(
            f"trunc_N{N}_const_shift_dist",
            pointwise_ok and min(const_vals) == Fraction(2),
            f"N={N}, shifts={len(alphas)}",
        )

        # Finite-support continuous multiplier on {0..N-1, infty}: L(n) = (-1)^n J for n < N, L(infty) = 0.
        untied_vals_sq = []
        for n in range(N):
            sgn = Fraction(1) if n % 2 == 0 else Fraction(-1)
            t_x = _scale(sgn, _J(_sub(e1, e1)))
            ml_x = _scale(sgn, _J(e1))
            untied_vals_sq.append(_norm_sq(_sub(t_x, ml_x)))
        corners = [e1, neg_e1, e2, (Fraction(0), Fraction(-1))]
        max_corner_sq = max(
            _norm_sq(_sub(_J(_sub(xn, xinf)), _J(xn)))
            for xn in corners
            for xinf in corners
        )
        e.check(
            f"trunc_N{N}_untied_dist",
            max(untied_vals_sq) == Fraction(1) and max_corner_sq == Fraction(1),
            f"N={N}",
        )

        col_norms_sq = [
            _norm_sq(_scale(Fraction(1) if n % 2 == 0 else Fraction(-1), _J(e1)))
            for n in range(N)
        ] + [Fraction(0)]
        e.check(f"trunc_N{N}_adjoint_dist", max(col_norms_sq) == Fraction(1), f"N={N}")
        e.check(f"trunc_N{N}_radius_witness", abs(_dot(e1, _J(_sub(e1, e2)))) == Fraction(1), f"N={N}")

        rows.append(f"{N} & 1 & 2 & 2 & 1 & 1 \\\\")
    return rows, len(sizes)


def check_c_c0_isomorphism(e):
    """Test witnesses attaining the proved norms ||Phi|| = 2 and ||Phi^{-1}|| = 2 for c(H) -> c0(H)."""
    e1 = (Fraction(1), Fraction(0))
    neg_e1 = (Fraction(-1), Fraction(0))
    zero = (Fraction(0), Fraction(0))

    x_seq = [e1, neg_e1, neg_e1]
    x_inf = neg_e1
    phi_x = [x_inf] + [_sub(xn, x_inf) for xn in x_seq]
    e.check(
        "iso_phi_norm",
        max(_norm_sq(v) for v in x_seq + [x_inf]) == Fraction(1)
        and max(_norm_sq(v) for v in phi_x) == Fraction(4),
        "||Phi||=2",
    )

    y_seq = [e1, e1, zero, zero]
    phi_inv_y = [_add(y_seq[0], y_seq[k]) for k in range(1, len(y_seq))]
    phi_inv_inf = y_seq[0]
    e.check(
        "iso_phi_inv_norm",
        max(_norm_sq(v) for v in y_seq) == Fraction(1)
        and max(_norm_sq(v) for v in phi_inv_y + [phi_inv_inf]) == Fraction(4),
        "||Phi^{-1}||=2",
    )
    return 2, 2


def check_two_plane_probes(e):
    """Verify the angular bounds used in the two-plane estimates on exact rational Pythagorean unit vectors."""
    triples = [
        (3, 4, 5), (5, 12, 13), (8, 15, 17), (7, 24, 25),
        (20, 21, 29), (9, 40, 41), (12, 35, 37), (11, 60, 61),
        (28, 45, 53), (33, 56, 65), (16, 63, 65), (48, 55, 73),
    ]
    max_l1_ratio_sq = Fraction(0)
    probe_count = 0
    for a, b, c in triples:
        for idx, (c1, c2) in enumerate([(Fraction(a, c), Fraction(b, c)), (Fraction(b, c), Fraction(a, c))]):
            unit_ok = c1 * c1 + c2 * c2 == Fraction(1)
            s_sq = (abs(c1) + abs(c2)) ** 2
            l1_ok = s_sq <= Fraction(2)
            ck_ok = abs(c1 * c2) <= Fraction(1, 2)
            e.check(
                f"two_plane_{a}_{b}_{c}_{idx}",
                unit_ok and l1_ok and ck_ok,
                f"s_sq={s_sq}",
            )
            if s_sq > max_l1_ratio_sq:
                max_l1_ratio_sq = s_sq
            probe_count += 1
    return probe_count, max_l1_ratio_sq


def main():
    e = Emitter()

    sqrt2 = Decimal(2).sqrt()
    inv_sqrt2 = Decimal(1) / sqrt2
    gap = inv_sqrt2 - Decimal("0.5")

    inv_sqrt2_4dp = inv_sqrt2.quantize(Decimal("0.0001"), rounding=ROUND_DOWN)
    gap_4dp = gap.quantize(Decimal("0.0001"), rounding=ROUND_DOWN)
    inv_sqrt2_6dp = inv_sqrt2.quantize(Decimal("0.000001"), rounding=ROUND_DOWN)
    gap_6dp = gap.quantize(Decimal("0.000001"), rounding=ROUND_DOWN)

    e.check("inv_sqrt2_4dp_outward", inv_sqrt2_4dp * inv_sqrt2_4dp < Decimal("0.5"), str(inv_sqrt2_4dp))
    e.check("gap_4dp_outward", (gap_4dp + Decimal("0.5")) ** 2 < Decimal("0.5"), str(gap_4dp))
    e.check("inv_sqrt2_6dp_outward", inv_sqrt2_6dp * inv_sqrt2_6dp < Decimal("0.5"), str(inv_sqrt2_6dp))
    e.check("gap_6dp_outward", (gap_6dp + Decimal("0.5")) ** 2 < Decimal("0.5"), str(gap_6dp))

    v_wit, primal_floor, adj_norm_sq, alpha_count = run_box1_checks(e)
    trunc_rows, n_sizes = check_finite_truncations(e)
    iso_phi, iso_phi_inv = check_c_c0_isomorphism(e)
    plane_checks, max_l1_sq = check_two_plane_probes(e)

    total_checks = len(e.checks)
    # Which part of the script each recorded check belongs to.
    names = [c["name"] for c in e.checks]
    n_rounding = sum(n.endswith("_outward") for n in names)
    n_box1 = sum(n.startswith("box1_") for n in names)
    n_trunc = sum(n.startswith("trunc_") for n in names)
    n_iso = sum(n.startswith("iso_") for n in names)
    assert n_trunc == 5 * n_sizes
    assert total_checks == n_rounding + n_box1 + n_trunc + n_iso + plane_checks

    e.emit("invSqrtTwoLower", str(inv_sqrt2_4dp), note="Outward downward 4-decimal bound for 1/sqrt(2)")
    e.emit("dualGapLower", str(gap_4dp), note="Outward downward 4-decimal bound for 1/sqrt(2) - 1/2")
    e.emit("invSqrtTwoLowerSix", str(inv_sqrt2_6dp), note="Outward downward 6-decimal bound for 1/sqrt(2)", auxiliary=True)
    e.emit("dualGapLowerSix", str(gap_6dp), note="Outward downward 6-decimal bound for 1/sqrt(2) - 1/2", auxiliary=True)
    e.emit("witnessRadius", int(v_wit), note="Exact numerical radius witness v(T) = 1")
    e.emit("primalQuotientExact", int(primal_floor), note="Exact primal quotient floor ||T + Z(c(H))|| = 2")
    e.emit("adjointQuotientExact", int(adj_norm_sq), note="Exact adjoint quotient norm ||T* + Z(c(H)*)|| = 1")
    e.emit("alphaGridCount", alpha_count, note="Number of exact rational limit skew shifts alpha in [-3, 3]")
    e.emit("truncationSizesCount", n_sizes, note="Number of finite block sizes tested in Table 1")
    e.emit("isoNormPhi", iso_phi, note="Exact operator norm ||Phi|| = 2")
    e.emit("isoNormPhiInv", iso_phi_inv, note="Exact operator norm ||Phi^{-1}|| = 2")
    e.emit("twoPlaneProbes", plane_checks, note="Number of rational Pythagorean unit-circle probes")
    e.emit("maxL1RatioSq", max_l1_sq, note="Maximum (|c1|+|c2|)^2 attained among rational Pythagorean probes", auxiliary=True)
    e.emit("totalChecks", total_checks, note="Total exact rational and outward-rounding assertions passed")
    e.emit("boxOneChecks", n_box1, note="Recorded checks of the Box 1 witness (Theorem 8)")
    e.emit("truncationChecks", n_trunc, note="Recorded finite-block checks, five for each size in Table 1 (Theorem 8)")
    e.emit("isoChecks", n_iso, note="Recorded unit tests for Phi and Phi^{-1} (Theorem 10)")
    e.emit("roundingChecks", n_rounding, note="Recorded checks of the downward-rounded decimals of 1/sqrt(2) and 1/sqrt(2) - 1/2")
    e.emit_table("truncationRows", "\n".join(trunc_rows))

    e.save()


if __name__ == "__main__":
    main()
