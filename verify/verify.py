#!/usr/bin/env python3
"""Finite symbolic checks for the VandeBogert-Walker equality paper.

1. For 3 <= d <= 5 and 1 <= t < d, check the perturbed matrices and the
   two local formulas (all r < d), including polynomial identities over
   the integers before imposing F = 0. For t = 0 and 2 <= d <= 5, check
   the square modulo the socle relations and one changed entry.
2. Check the two-by-two adjugate identity and the resulting factorization.
3. Test residues, polynomial evaluations, selected compositions and the
   indicated field inverse and matrix entries in examples 3A-3H.

The proofs of exactness on the punctured spectrum, ideal nonmembership,
unit-class invariance and the classification are in the paper.
"""
import itertools
import sympy as sp


def exterior_basis(d, k):
    return list(itertools.combinations(range(d), k))


def wedge_sign(a, b):
    set_a = set(a)
    for x in b:
        if x in set_a:
            return 0, None
    lst = list(a) + list(b)
    inv = 0
    for i in range(len(lst)):
        for j in range(i + 1, len(lst)):
            if lst[i] > lst[j]:
                inv += 1
    return (-1 if inv % 2 else 1), tuple(sorted(lst))


def koszul_diff_matrix(y_syms, k):
    d = len(y_syms)
    src = exterior_basis(d, k)
    dst = exterior_basis(d, k - 1)
    dst_idx = {b: i for i, b in enumerate(dst)}
    M = sp.zeros(len(dst), len(src))
    for col, tup in enumerate(src):
        for r, idx in enumerate(tup):
            rem = tup[:r] + tup[r + 1:]
            sign = -1 if (r % 2) else 1
            M[dst_idx[rem], col] += sign * y_syms[idx]
    return M


def pi_contract_01(tup):
    if len(tup) >= 2 and tup[0] == 0 and tup[1] == 1:
        return tup[2:]
    return None


def delta_matrix(d, v_vec, k):
    src = exterior_basis(d, k)
    dst = exterior_basis(d, k - 1)
    dst_idx = {b: i for i, b in enumerate(dst)}
    M = sp.zeros(len(dst), len(src))
    for col, tup in enumerate(src):
        eta = pi_contract_01(tup)
        if eta is None:
            continue
        for i, coeff in enumerate(v_vec):
            if coeff == 0:
                continue
            sgn, merged = wedge_sign((i,), eta)
            if sgn != 0:
                M[dst_idx[merged], col] += sgn * coeff
    return M


def N_operator_matrix(d, w_dict, k):
    basis = exterior_basis(d, k)
    idx_map = {b: i for i, b in enumerate(basis)}
    M = sp.zeros(len(basis), len(basis))
    for col, tup in enumerate(basis):
        eta = pi_contract_01(tup)
        if eta is None:
            continue
        for pair, coeff in w_dict.items():
            if coeff == 0:
                continue
            sgn, merged = wedge_sign(pair, eta)
            if sgn != 0:
                M[idx_map[merged], col] += sgn * coeff
    return M


def check_polynomial_matrix(lhs, rhs, generators):
    """Compare both sides entrywise in ZZ[generators], with no relations."""
    assert lhs.shape == rhs.shape
    for index, (left, right) in enumerate(zip(lhs, rhs)):
        if left == right == 0:
            continue
        a = sp.Poly(left, *generators, domain=sp.ZZ)
        b = sp.Poly(right, *generators, domain=sp.ZZ)
        assert a == b, (divmod(index, lhs.cols), a - b)


def check_zero_mod_relation(matrix, relation):
    """Reduce modulo F in ZZ using its leading term u*z with coefficient 1."""
    for entry in matrix:
        if entry != 0:
            poly = sp.Poly(entry, *relation.gens, domain=sp.ZZ)
            assert poly.rem(relation, auto=False).is_zero, poly


def check_chart(partials, p_primes, pi, relation, s, W, r, factor):
    """Check the formula w = W/s, with chain defect factor * F * e_r wedge pi."""
    d = len(partials)
    C = W.get((0, 1), sp.Integer(0))
    F = relation.as_expr()
    # Indices in the exterior basis start at 0. Transposing contraction
    # by the r-th dual basis vector gives left multiplication by e_r.
    e_r = [int(i == r) for i in range(d)]
    M, Phi = {}, {}
    for k in range(d + 1):
        N_W = N_operator_matrix(d, W, k)
        I = sp.eye(N_W.rows)
        M[k] = s * I + N_W
        inverse_numerator = (s + C) * I - N_W
        target = s * (s + C) * I
        check_polynomial_matrix(M[k] * inverse_numerator, target, relation.gens)
        check_polynomial_matrix(inverse_numerator * M[k], target, relation.gens)

        # Also check the original rational inverse, using only s and s+C.
        Phi[k] = I + N_W / s
        Phi_inv = I - N_W / (s + C)
        assert (Phi[k] * Phi_inv - I).applyfunc(sp.cancel).is_zero_matrix

    for k in range(1, d + 1):
        defect = partials[k] * M[k] - M[k - 1] * p_primes[k]
        wedge_pi = sp.zeros(*defect.shape)
        if k >= 2:
            wedge_pi = koszul_diff_matrix(e_r, k - 1).T * pi[k]
        check_polynomial_matrix(defect, factor * F * wedge_pi, relation.gens)

        # For the rational chain map, clear its sole denominator s and
        # reduce modulo F. When s = y_r this leaves u uninverted.
        diff = partials[k] * Phi[k] - Phi[k - 1] * p_primes[k]
        check_zero_mod_relation((s * diff).applyfunc(sp.cancel), relation)


def verify_part1_exterior_perturbation():
    print("[Part 1] Exterior matrices in the indicated dimensions and depths")
    for d in range(3, 6):
        # Build pi independently of the basis-deletion code used in delta and N.
        e1, e2 = sp.eye(d).tolist()[:2]
        pi = {k: koszul_diff_matrix(e2, k - 1) * koszul_diff_matrix(e1, k)
              for k in range(2, d + 1)}
        for t in range(1, d):
            u, z = sp.symbols('u z')
            y = list(sp.symbols(f'y1:{d}')) + [u**2]
            a0 = sp.symbols(f'a0_1:{t+1}')
            v = [u * a for a in a0] + [sp.Integer(0)] * (d - 1 - t) + [-z]
            F = u * z - sum(a0[i] * y[i] for i in range(t))
            relation = sp.Poly(F, z, u, *y[:-1], *a0, domain=sp.ZZ)

            partials = {k: koszul_diff_matrix(y, k) for k in range(1, d + 1)}
            deltas = {k: delta_matrix(d, v, k) for k in range(1, d + 1)}
            p_primes = {k: partials[k] + deltas[k] for k in range(1, d + 1)}
            assert sum(len(exterior_basis(d, k)) for k in range(d + 1)) == 2**d
            assert p_primes[1] == partials[1]
            assert p_primes[2][d - 1, 0] == -z

            for k in range(2, d + 1):
                assert (deltas[k - 1] * deltas[k]).is_zero_matrix
                square = p_primes[k - 1] * p_primes[k]
                check_polynomial_matrix(square, -u * F * pi[k], relation.gens)
                check_zero_mod_relation(square, relation)

            # Case 2(a): s = u, W = -sum_i a0_i e_i wedge e_d, C = 0.
            W = {(i, d - 1): -a0[i] for i in range(t)}
            assert (0, 1) not in W
            check_chart(partials, p_primes, pi, relation, u, W, d - 1, 1)

            # Case 2(b): s = y_r, W = -v wedge e_r. Test u | C before
            # localization. The proof uses u in the prime to make s+C a unit.
            for r in range(d - 1):
                W = {}
                for i, coeff in enumerate(v):
                    sign, pair = wedge_sign((i,), (r,))
                    if sign and coeff != 0:
                        W[pair] = -sign * coeff
                C = W.get((0, 1), sp.Integer(0))
                assert C.subs(u, 0) == 0
                check_chart(partials, p_primes, pi, relation, y[r], W, r, u)
            print(f"  PASS d={d}, t={t}: total rank, first row, -z, squares, "
                  f"chain defects and inverse products ({d} charts)")

    # Theorem 3.2, Case 1: t = 0 for d in {2, 3, 4, 5}.
    for d in [2, 3, 4, 5]:
        y = list(sp.symbols(f'y1:{d+1}'))
        z = sp.Symbol('z')
        v = [-z] + [sp.Integer(0)] * (d - 1)
        partials = {k: koszul_diff_matrix(y, k) for k in range(1, d + 1)}
        deltas = {k: delta_matrix(d, v, k) for k in range(1, d + 1)}
        p_primes = {k: partials[k] + deltas[k] for k in range(1, d + 1)}
        for k in range(2, d + 1):
            prod = p_primes[k - 1] * p_primes[k]
            for r in range(prod.rows):
                for c in range(prod.cols):
                    expr = sp.expand(prod[r, c])
                    for yi in y:
                        expr = expr.subs(z * yi, 0)
                    assert sp.simplify(expr) == 0
        assert p_primes[2][0, 0] == -y[1] - z
        print(f"  PASS d={d}, t=0: square zero modulo z*y_i, entry -y2-z")


def verify_part2_adjugate():
    print("\n[Part 2] Two-by-two change of basis")
    a, b, lam, mu, p, q, r, s, u, u_prime = sp.symbols('a b lam mu p q r s u u_prime')
    M = sp.Matrix([[p, q], [r, s]])
    # (a', b') = lam^{-1} * (a, b) * M
    ab_prime = (sp.Matrix([[a, b]]) * M) / lam
    a_prime, b_prime = ab_prime[0, 0], ab_prime[0, 1]
    lhs = M * sp.Matrix([[-b_prime], [a_prime]])
    rhs = (M.det() / lam) * sp.Matrix([[-b], [a]])
    assert sp.simplify(lhs - rhs).is_zero_matrix
    # Factor the difference of the two columns. Deducing that the scalar
    # vanishes for a chain isomorphism uses D(a) and D(b) in Proposition D.
    lhs_iso = sp.simplify(u_prime * lhs - mu * u * sp.Matrix([[-b], [a]]))
    factor = sp.simplify(u_prime * M.det() / lam - mu * u)
    assert sp.simplify(lhs_iso - factor * sp.Matrix([[-b], [a]])).is_zero_matrix
    print("  PASS: adjugate identity and column factorization with scalar u'*det(M)/lam - mu*u")


def verify_part3_examples():
    print("\n[Part 3] Selected residue, polynomial and matrix checks")
    x, y, z, w, s = sp.symbols('x y z w s')

    # 3A: Only the residues of odd constant terms in Corollary C(2).
    odd_constants = range(1, 16, 2)
    checked_pairs = 0
    for c1, c2 in itertools.product(odd_constants, repeat=2):
        assert c1 % 2 == c2 % 2 == 1
        checked_pairs += 1
    assert checked_pairs == 64
    print(f"  PASS (3A): {checked_pairs} pairs of odd constants modulo 16 reduce to (1,1) modulo 2")

    # 3B: Evaluate every polynomial of total degree at most two in F2[x,y]
    # at the two points of Corollary C(3). For residues (1,1), test
    # f - 1 in (x(x+1), y) by setting y = 0 and dividing by x(x+1).
    monomials = [sp.Integer(1), x, y, x**2, x * y, y**2]
    hits = 0
    for bits in itertools.product([0, 1], repeat=len(monomials)):
        f = sum(b * m for b, m in zip(bits, monomials))
        v1 = int(f.subs({x: 0, y: 0})) % 2
        v2 = int(f.subs({x: 1, y: 0})) % 2
        if (v1, v2) == (1, 1):
            at_y0 = sp.Poly(f.subs(y, 0) - 1, x, modulus=2)
            assert at_y0.rem(sp.Poly(x**2 + x, x, modulus=2)).is_zero
            hits += 1
    assert hits == 16
    print(f"  PASS (3B): {hits} of 64 polynomials of degree at most two give (1,1), "
          "each with x(x+1) dividing f(x,0)-1 over F2")

    # 3C: Compose (x,y) with (alpha*y,alpha*x)^t and check the inverse
    # of alpha in F4 = F2[alpha]/(alpha^2 + alpha + 1).
    alpha = sp.Symbol('alpha')

    def reduce_F4(expr):
        _, remainder = sp.reduced(expr, [alpha**2 + alpha + 1], alpha, x, y, modulus=2)
        return remainder

    assert reduce_F4(x * (alpha * y) + y * (alpha * x)) == 0
    assert reduce_F4(alpha * (alpha + 1)) == 1
    print("  PASS (3C): x*(alpha*y) + y*(alpha*x) = 0 and alpha*(alpha+1) = 1 over F4")

    # 3D: A single composition (x,y^2) (y^2+yz,x)^t modulo (z^2,xz).
    composite = x * (y**2 + y * z) + y**2 * x
    _, remainder = sp.reduced(composite, [z**2, x*z], x, y, z, modulus=2)
    assert remainder == 0
    print("  PASS (3D): x*(y^2+yz) + y^2*x = 0 in F2[x,y,z]/(z^2,xz)")

    # 3E: Only xy+yx on the first component of F2[[x,y]] x_{F2} F2[[z]].
    # This calculation does not involve the one-dimensional component.
    assert sp.Poly(x * y + y * x, x, y, modulus=2).as_expr() == 0
    print("  PASS (3E): xy + yx = 0 in F2[x,y] (first component only)")

    # 3F-3H: Use pairs of polynomials over F2. Check the gluing condition
    # and zero constant terms for all entries, and multiply adjacent matrices.
    # 3F: d=3, t=1. Glue along the common residue field.
    x1, x2, x3, y1, y2, y3 = sp.symbols('x1 x2 x3 y1 y2 y3')
    GF2_6 = lambda e: sp.Poly(sp.expand(e), x1, x2, x3, y1, y2, y3, modulus=2).as_expr()
    add2 = lambda p1, p2: (GF2_6(p1[0] + p2[0]), GF2_6(p1[1] + p2[1]))
    mul2 = lambda p1, p2: (GF2_6(p1[0] * p2[0]), GF2_6(p1[1] * p2[1]))
    in_R = lambda p: GF2_6(p[0].subs({x1: 0, x2: 0, x3: 0}) - p[1].subs({y1: 0, y2: 0, y3: 0})) == 0
    in_m = lambda p: in_R(p) and GF2_6(p[0].subs({x1: 0, x2: 0, x3: 0})) == 0
    zero2 = (sp.Integer(0), sp.Integer(0))

    p1 = (x1, y1)
    p2 = (x2, y2)
    u_3 = (x3, y3)
    p3 = mul2(u_3, u_3)
    z_3 = (x1, sp.Integer(0))
    # z_3 * u_3 = (x1*x3, 0) = (x3, 0)*(x1, y1) => a0_1 = (x3, 0), a1 = u_3 * a0_1 = (x3^2, 0)
    a0_1 = (x3, sp.Integer(0))
    a1 = mul2(u_3, a0_1)
    assert in_R(a0_1) and in_m(a1) and in_m(z_3)
    assert mul2(z_3, u_3) == mul2(a0_1, p1)
    assert mul2(z_3, p3) == mul2(a1, p1)

    # Perturbation with v = a1*e1 - z_3*e3.
    # Basis K1: e1, e2, e3; K2: e12, e13, e23; K3: e123
    # d1 = [p1, p2, p3]
    # d2 = [[p2 + a1, p3, 0], [p1, 0, p3], [z, p1, p2]] (char 2 signs)
    # d3 = [p3, p2 + a1, p1]^t
    d1_3 = [[p1, p2, p3]]
    d2_3 = [
        [add2(p2, a1), p3, zero2],
        [p1, zero2, p3],
        [z_3, p1, p2],
    ]
    d3_3 = [[p3], [add2(p2, a1)], [p1]]

    def matmul2(A, B):
        out = []
        for i in range(len(A)):
            row = []
            for j in range(len(B[0])):
                acc = zero2
                for k in range(len(B)):
                    acc = add2(acc, mul2(A[i][k], B[k][j]))
                row.append(acc)
            out.append(row)
        return out

    for M in [d1_3, d2_3, d3_3]:
        for row in M:
            for e in row:
                assert in_m(e)
    assert all(e == zero2 for row in matmul2(d1_3, d2_3) for e in row)
    assert all(e == zero2 for row in matmul2(d2_3, d3_3) for e in row)
    print("  PASS (3F): d=3, t=1, coefficient relations, entries in m and two zero products")

    # 3G: d=3, t=2. The polynomials must agree along the s-axis.
    GF2_5 = lambda e: sp.Poly(sp.expand(e), x, y, z, w, s, modulus=2).as_expr()
    add5 = lambda a, b: (GF2_5(a[0] + b[0]), GF2_5(a[1] + b[1]))
    mul5 = lambda a, b: (GF2_5(a[0] * b[0]), GF2_5(a[1] * b[1]))
    in_R3 = lambda a: GF2_5(a[0].subs({x: 0, y: 0}) - a[1].subs({z: 0, w: 0})) == 0
    in_m3 = lambda a: in_R3(a) and GF2_5(a[0].subs({x: 0, y: 0, s: 0})) == 0
    zero5 = (sp.Integer(0), sp.Integer(0))

    q1 = (s, s)
    q2 = (x, z)
    u_q = (y, w)
    q3 = mul5(u_q, u_q)
    z_q = (x, sp.Integer(0))
    a1_q = zero5
    a2_q = (y**2, sp.Integer(0))
    d1_q = [[q1, q2, q3]]
    d2_q = [
        [add5(q2, a1_q), q3, zero5],
        [add5(q1, a2_q), zero5, q3],
        [z_q, q1, q2],
    ]
    d3_q = [[q3], [add5(q2, a1_q)], [add5(q1, a2_q)]]

    def matmul5(A, B):
        out = []
        for i in range(len(A)):
            row = []
            for j in range(len(B[0])):
                acc = zero5
                for k in range(len(B)):
                    acc = add5(acc, mul5(A[i][k], B[k][j]))
                row.append(acc)
            out.append(row)
        return out

    for M in [d1_q, d2_q, d3_q]:
        for row in M:
            for e in row:
                assert in_m3(e)
    assert all(e == zero5 for row in matmul5(d1_q, d2_q) for e in row)
    assert all(e == zero5 for row in matmul5(d2_q, d3_q) for e in row)
    print("  PASS (3G): d=3, t=2, entries in m and two zero products")

    # 3H: d=4, t=2. Again the polynomials must agree along the s-axis.
    GF2_7 = lambda e: sp.Poly(sp.expand(e), x1, x2, x3, y1, y2, y3, s, modulus=2).as_expr()
    add7 = lambda a, b: (GF2_7(a[0] + b[0]), GF2_7(a[1] + b[1]))
    mul7 = lambda a, b: (GF2_7(a[0] * b[0]), GF2_7(a[1] * b[1]))
    in_R4 = lambda a: GF2_7(a[0].subs({x1: 0, x2: 0, x3: 0}) - a[1].subs({y1: 0, y2: 0, y3: 0})) == 0
    in_m4 = lambda a: in_R4(a) and GF2_7(a[0].subs({x1: 0, x2: 0, x3: 0, s: 0})) == 0
    zero7 = (sp.Integer(0), sp.Integer(0))

    r_params = [(s, s), (x1, y1), (x2, y2), (x3**2, y3**2)]
    z4 = (x1, sp.Integer(0))
    # Here u = (x3,y3) and z4*u = (x3,0)*(x1,y1).
    v4 = [zero7, (x3**2, sp.Integer(0)), zero7, z4]
    # Build the four differentials in characteristic two.
    def build_char2_diff(k):
        src = exterior_basis(4, k)
        dst = exterior_basis(4, k - 1)
        dst_idx = {b: i for i, b in enumerate(dst)}
        M = [[zero7 for _ in range(len(src))] for _ in range(len(dst))]
        for col, tup in enumerate(src):
            for idx_pos, idx in enumerate(tup):
                rem = tup[:idx_pos] + tup[idx_pos + 1:]
                M[dst_idx[rem]][col] = add7(M[dst_idx[rem]][col], r_params[idx])
            eta = pi_contract_01(tup)
            if eta is not None:
                for i in range(4):
                    if v4[i] == zero7:
                        continue
                    sgn, merged = wedge_sign((i,), eta)
                    if sgn != 0:
                        M[dst_idx[merged]][col] = add7(M[dst_idx[merged]][col], v4[i])
        return M

    def matmul7(A, B):
        out = []
        for i in range(len(A)):
            row = []
            for j in range(len(B[0])):
                acc = zero7
                for k in range(len(B)):
                    acc = add7(acc, mul7(A[i][k], B[k][j]))
                row.append(acc)
            out.append(row)
        return out

    D4 = {k: build_char2_diff(k) for k in range(1, 5)}
    for k in range(1, 5):
        for row in D4[k]:
            for e in row:
                assert in_m4(e)
    for k in range(2, 5):
        assert all(e == zero7 for row in matmul7(D4[k - 1], D4[k]) for e in row)
    # Check the entry itself. This does not test ideal nonmembership.
    assert D4[2][3][0] == z4
    print("  PASS (3H): d=4, t=2, entries in m, three zero products and the z4 entry")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("These checks require Python assertions. Run without -O or -OO.")
    verify_part1_exterior_perturbation()
    verify_part2_adjugate()
    verify_part3_examples()
    print("\nAll listed symbolic and finite checks passed.")
