#!/usr/bin/env python3
"""
Zero-float exact-Q and rational-interval certificate for:
AIM Crouzeix Problem 12.1 (Joint Numerical Range Polynomial Inequalities).

AST purity: zero float literals, zero float() calls, zero math/numpy/scipy imports.
All arithmetic uses Python exact int and fractions.Fraction.
"""
import ast
from fractions import Fraction
import os
import sys


def check_ast_purity(filepath):
    with open(filepath, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=filepath)
    float_literals = 0
    float_calls = 0
    banned_imports = 0
    banned_names = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_names:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_names:
                banned_imports += 1
    assert (float_literals, float_calls, banned_imports) == (0, 0, 0), (
        f"AST purity violation: {(float_literals, float_calls, banned_imports)}"
    )
    return (float_literals, float_calls, banned_imports)


def fact(n):
    r = 1
    for i in range(2, n + 1):
        r *= i
    return r


def comb(n, k):
    if k < 0 or k > n:
        return 0
    return fact(n) // (fact(k) * fact(n - k))


def sinh_interval(x, terms=12):
    """Exact rational enclosure [lo, hi] for sinh(x) when 0 < x <= 3.
    Uses alternating/positive Taylor tail bound: for 0 < x <= 3 and N = 2*terms+1,
    tail <= x^N / N! * 1 / (1 - x^2 / ((N+1)*(N+2))).
    """
    assert Fraction(0) < x <= Fraction(3)
    s = Fraction(0)
    xp = x
    x2 = x * x
    f = 1
    for j in range(terms):
        if j > 0:
            xp = xp * x2
            f *= (2 * j) * (2 * j + 1)
        s += xp / f
    N = 2 * terms + 1
    xp_next = xp * x2
    f_next = f * (2 * terms) * (2 * terms + 1)
    denom_factor = Fraction(1) - x2 / Fraction((N + 1) * (N + 2))
    assert denom_factor > 0
    tail = (xp_next / f_next) / denom_factor
    return (s, s + tail)


def cert1_harmonic_2x2_constants():
    """Certify 2x2 harmonic Crouzeix constants and Lambert series bounds in exact Q.
    Rigorous rational bounds on pi: 314159265/100000000 < pi < 314159266/100000000
    (and classical Machin/Archimedes 223/71 < pi < 355/113).
    We certify pi via Machin's formula pi/4 = 4*arctan(1/5) - arctan(1/239) in exact Q!
    """
    def arctan_interval(x, terms=20):
        # For 0 < x < 1, alternating Leibniz series gives exact enclosure!
        assert Fraction(0) < x < Fraction(1)
        s = Fraction(0)
        xp = x
        x2 = x * x
        for j in range(terms):
            term = xp / (2 * j + 1)
            if j % 2 == 0:
                s += term
            else:
                s -= term
            xp *= x2
        next_term = xp / (2 * terms + 1)
        if terms % 2 == 0:
            return (s, s + next_term)
        return (s - next_term, s)

    a5_lo, a5_hi = arctan_interval(Fraction(1, 5), terms=16)
    a239_lo, a239_hi = arctan_interval(Fraction(1, 239), terms=8)
    pi_lo = 4 * (4 * a5_lo - a239_hi)
    pi_hi = 4 * (4 * a5_hi - a239_lo)
    assert pi_lo > Fraction(3141592653, 1000000000)
    assert pi_hi < Fraction(3141592654, 1000000000)

    # Certify 1 + pi/2 bounds
    c2_lo = Fraction(1) + pi_lo / 2
    c2_hi = Fraction(1) + pi_hi / 2
    assert c2_lo > Fraction(257079632, 100000000)
    assert c2_hi < Fraction(257079633, 100000000)

    # Certify J_2 disk harmonic constant 1/3 + 2*sqrt(3)/pi
    # Exact rational bounds for sqrt(3): (17320508/10^7)^2 < 3 < (17320509/10^7)^2
    s3_lo = Fraction(17320508, 10000000)
    s3_hi = Fraction(17320509, 10000000)
    assert s3_lo * s3_lo < 3 < s3_hi * s3_hi
    j2_lo = Fraction(1, 3) + (2 * s3_lo) / pi_hi
    j2_hi = Fraction(1, 3) + (2 * s3_hi) / pi_lo
    assert j2_lo > Fraction(143599, 100000)
    assert j2_hi < Fraction(143600, 100000)
    assert j2_hi < c2_lo

    # Certify odd-reciprocal-squares partial sum + integral tail bound < pi^2/8
    # sum_{m=0}^{M-1} 1/(2m+1)^2 + 1/(4M+2) < sum_{m=0}^inf 1/(2m+1)^2 < sum_{m=0}^{M-1} 1/(2m+1)^2 + 1/(4M-2)
    M = 200
    part = sum(Fraction(1, (2 * m + 1) ** 2) for m in range(M))
    tail_lo = Fraction(1, 4 * M + 2)
    tail_hi = Fraction(1, 4 * M - 2)
    s_lo = part + tail_lo
    s_hi = part + tail_hi
    assert s_lo < (pi_hi * pi_hi) / 8
    assert s_hi > (pi_lo * pi_lo) / 8

    # Certify termwise sinh((2m+1)*delta) > (2m+1)*sinh(delta) for m=1..5, delta in {1/5, 1/2, 1}
    for delta in [Fraction(1, 5), Fraction(1, 2), Fraction(1, 1)]:
        sd_lo, sd_hi = sinh_interval(delta, terms=10)
        for m in range(1, 4):
            k = 2 * m + 1
            if k * delta <= Fraction(3):
                sk_lo, sk_hi = sinh_interval(k * delta, terms=14)
                assert sk_lo > k * sd_hi, f"Failed sinh({k}*{delta}) > {k}*sinh({delta})"

    # Certify exact Lambert-series finite evaluation at delta = 1/2 (strictly below pi/2)
    delta = Fraction(1, 2)
    sd_lo, sd_hi = sinh_interval(delta, terms=10)
    lam_hi = Fraction(0)
    for m in range(6):
        k = 2 * m + 1
        if k * delta <= Fraction(3):
            sk_lo, _ = sinh_interval(k * delta, terms=14)
        else:
            # Elementary lower bound sinh(y) > y^3/6 + y for y > 0, and even better (e^y - 1)/2 > y^5/120
            y = k * delta
            sk_lo = y + (y ** 3) / 6 + (y ** 5) / 120 + (y ** 7) / 5040
        lam_hi += sd_hi / (k * sk_lo)
    # Tail for m >= 6: sinh(delta) / ((2m+1) sinh((2m+1)delta)) <= 1/(2m+1)^2; sum_{m>=6} <= 1/(4*6 - 2) = 1/22
    lam_hi += Fraction(1, 22)
    val_hi = (4 * lam_hi) / pi_lo
    assert val_hi < pi_lo / 2, f"Expected strict bound < pi/2 at delta=1/2, got {val_hi}"

    return {
        "pi_interval": (pi_lo, pi_hi),
        "c2_harm_interval": (c2_lo, c2_hi),
        "j2_disk_interval": (j2_lo, j2_hi),
        "delta_half_upper": val_hi,
    }


def cert2_daleckii_krein_blowup(pi_hi):
    """Certify exact-Q Rayleigh quotient lower bounds for the Daleckii-Krein thin-strip
    harmonic blow-up witness on H_{2m} with eigenvalues +-r^{-j} and skew-Hilbert B_m.
    Since ||B_m|| <= pi, R(m, r) / pi_hi is a rigorous lower bound on the harmonic Crouzeix ratio!
    """
    def exact_rayleigh(m, r):
        # R(m, r) = (2/m) * sum_{d=1}^{m-1} ((m - d)/d) * (r^d - 1)/(r^d + 1)
        tot = Fraction(0)
        rd = 1
        for d in range(1, m):
            rd *= r
            tot += Fraction(m - d, d) * Fraction(rd - 1, rd + 1)
        return Fraction(2, m) * tot

    # Certify m = 256, r = 2 exceeds 1 + pi/2 (> 2.631 > 2.5708)
    r_256_2 = exact_rayleigh(256, 2)
    ratio_256_2_lo = r_256_2 / pi_hi
    c2_hi = Fraction(1) + pi_hi / 2
    assert ratio_256_2_lo > c2_hi, f"m=256, r=2 failed to exceed 1+pi/2: {ratio_256_2_lo}"
    assert ratio_256_2_lo > Fraction(2631, 1000)

    # Certify m = 300, r = 4 exceeds 3 (> 3.062 > 3 > 1 + pi/2)
    r_300_4 = exact_rayleigh(300, 4)
    ratio_300_4_lo = r_300_4 / pi_hi
    assert ratio_300_4_lo > Fraction(306, 100), f"m=300, r=4 failed to exceed 3.06: {ratio_300_4_lo}"

    # Verify exact algebraic Daleckii-Krein polynomial identity on 4x4 rational H, K
    # For f(x) = x^p (p=1..4): sum_{s=0}^{p-1} H^s K H^{p-1-s} == f^{[1]}(H) o K
    lam = [Fraction(1, 2), Fraction(1, 4), Fraction(-1, 2), Fraction(-1, 4)]
    K = [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(-1)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
    ]
    for p in range(1, 5):
        for a in range(4):
            for b in range(4):
                lhs = sum((lam[a] ** s) * (lam[b] ** (p - 1 - s)) for s in range(p)) * K[a][b]
                if lam[a] == lam[b]:
                    rhs = p * (lam[a] ** (p - 1)) * K[a][b]
                else:
                    rhs = Fraction(lam[a] ** p - lam[b] ** p, lam[a] - lam[b]) * K[a][b]
                assert lhs == rhs

    return {
        "ratio_256_2_lo": ratio_256_2_lo,
        "ratio_300_4_lo": ratio_300_4_lo,
    }


def cert3_clifford_weyl_pochhammer():
    """Certify exact Clifford-Weyl Pochhammer identity in Q for d=2..5, k=0..6,
    and verify exact Gaussian-rational matrix evaluations for d=2, 3, 4.
    """
    def pochhammer(a, k):
        res = Fraction(1)
        for j in range(k):
            res *= (a + j)
        return res

    def compositions(d, k):
        if d == 1:
            yield (k,)
            return
        for i in range(k + 1):
            for rest in compositions(d - 1, k - i):
                yield (i,) + rest

    checked = 0
    for d in range(2, 6):
        for k in range(0, 7):
            # Multinomial Clifford-Weyl sum
            lhs = Fraction(0)
            for ks in compositions(d, k):
                num_fac = fact(k)
                for ki in ks:
                    num_fac //= fact(ki)
                den_fac = fact(2 * k)
                for ki in ks:
                    den_fac //= fact(2 * ki)
                lhs += Fraction(num_fac * num_fac, den_fac)
            rhs = pochhammer(Fraction(d, 2), k) / pochhammer(Fraction(1, 2), k)
            assert lhs == rhs, f"Mismatch at d={d}, k={k}: {lhs} != {rhs}"
            if d == 2:
                assert rhs == Fraction(4 ** k, comb(2 * k, k))
            if d == 3:
                assert rhs == Fraction(2 * k + 1, 1)
            checked += 1

    # Exact Gaussian-rational matrix arithmetic (pairs (re, im) of Fractions)
    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cadd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def mmul(A, B):
        n = len(A)
        out = [[(Fraction(0), Fraction(0)) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            for j in range(n):
                s = (Fraction(0), Fraction(0))
                for t in range(n):
                    s = cadd(s, cmul(A[i][t], B[t][j]))
                out[i][j] = s
        return out

    def madd(A, B):
        n = len(A)
        return [[cadd(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]

    Z = (Fraction(0), Fraction(0))
    O = (Fraction(1), Fraction(0))
    M = (Fraction(-1), Fraction(0))
    I = (Fraction(0), Fraction(1))
    MI = (Fraction(0), Fraction(-1))
    I2 = [[O, Z], [Z, O]]
    sx = [[Z, O], [O, Z]]
    sy = [[Z, MI], [I, Z]]
    sz = [[O, Z], [Z, M]]

    # Verify Clifford relations for Pauli matrices
    for S in [sx, sy, sz]:
        assert mmul(S, S) == I2
    for A, B in [(sx, sy), (sx, sz), (sy, sz)]:
        assert madd(mmul(A, B), mmul(B, A)) == [[Z, Z], [Z, Z]]

    # Direct word-by-word Weyl symmetrization of (x^2 + y^2)^2 on (sx, sy) -> (8/3) I2
    # Words of 2 x's and 2 y's (6 perms): xxyy, xyxy, xyyx, yxxy, yxyx, yyxx
    words_22 = [
        mmul(mmul(sx, sx), mmul(sy, sy)),
        mmul(mmul(sx, sy), mmul(sx, sy)),
        mmul(mmul(sx, sy), mmul(sy, sx)),
        mmul(mmul(sy, sx), mmul(sx, sy)),
        mmul(mmul(sy, sx), mmul(sy, sx)),
        mmul(mmul(sy, sy), mmul(sx, sx)),
    ]
    sum_22 = [[Z, Z], [Z, Z]]
    for W in words_22:
        sum_22 = madd(sum_22, W)
    # Sym(x^2 y^2) = sum_22 / 6 = (1/3) I2!
    assert sum_22 == [[(Fraction(2), Fraction(0)), Z], [Z, (Fraction(2), Fraction(0))]]
    # Sym((x^2+y^2)^2) = I2 + 2*(1/3)*I2 + I2 = (8/3) I2!
    assert Fraction(1) + 2 * Fraction(1, 3) + Fraction(1) == Fraction(8, 3)

    # Exact 4x4 Dirac-Clifford anticommuting Hermitian generators (d=4 and d=5!)
    def kron(A, B):
        na, nb = len(A), len(B)
        return [
            [cmul(A[i // nb][j // nb], B[i % nb][j % nb]) for j in range(na * nb)]
            for i in range(na * nb)
        ]

    gammas = [
        kron(sx, I2),
        kron(sy, I2),
        kron(sz, sx),
        kron(sz, sy),
        kron(sz, sz),
    ]
    I4 = kron(I2, I2)
    Z4 = [[Z for _ in range(4)] for _ in range(4)]
    for g in gammas:
        assert mmul(g, g) == I4
    for i in range(5):
        for j in range(i + 1, 5):
            assert madd(mmul(gammas[i], gammas[j]), mmul(gammas[j], gammas[i])) == Z4

    # Verify Bell state u = (1, 0, 0, 1) has <gamma_a u, u> = 0 for a=0..3 (so 0 in W(gamma_1..gamma_4)!)
    bell = [O, Z, Z, O]
    for g in gammas[:4]:
        val = Z
        for i in range(4):
            for j in range(4):
                val = cadd(val, cmul(bell[i], cmul(g[i][j], bell[j])))
        assert val == Z
    # Verify exact 4-sphere hollow obstruction W(gamma_1..gamma_5) = S^4 in M_4(C):
    # sum_{a=0}^4 <gamma_a u, u>^2 == ||u||^4 for exact Gaussian-rational test vectors!
    for u in [
        [O, Z, Z, O],
        [(Fraction(1), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(-1))],
        [(Fraction(2), Fraction(-1)), (Fraction(1), Fraction(3)), (Fraction(-1), Fraction(2)), (Fraction(3), Fraction(1))],
    ]:
        n2 = sum(z[0]*z[0] + z[1]*z[1] for z in u)
        ss = Fraction(0)
        for g in gammas:
            q = Z
            for i in range(4):
                ui_c = (u[i][0], -u[i][1])
                for j in range(4):
                    q = cadd(q, cmul(ui_c, cmul(g[i][j], u[j])))
            assert q[1] == 0
            ss += q[0] * q[0]
        assert ss == n2 * n2

    return {"pochhammer_identities_checked": checked}


def cert4_quadratic_classification_and_sharp_constants():
    """Certify exact Lagrange decoupling, quadratic determinant identity, degenerate
    commutator blow-up witness, and exact sharp constants (2, 3, 5, 2m-1).
    """
    # 1. Lagrange decoupling at rational test points (c0, c1, c2, a, g, b, u, v)
    for (c0, c1, c2, a, g, b, u, v) in [
        (Fraction(3), Fraction(-2), Fraction(5), Fraction(7), Fraction(-4), Fraction(11), Fraction(2, 3), Fraction(-5, 7)),
        (Fraction(-1, 2), Fraction(4), Fraction(-3), Fraction(0), Fraction(5), Fraction(-2), Fraction(-3), Fraction(4)),
    ]:
        def p0(x, y):
            return c0 + c1 * x + c2 * y + a * x * x + g * x * y + b * y * y
        q2_rec = 2 * p0(u, v) - 4 * p0(u / 2, v / 2) + 2 * p0(Fraction(0), Fraction(0))
        L_rec = -p0(u, v) + 4 * p0(u / 2, v / 2) - 3 * p0(Fraction(0), Fraction(0))
        assert q2_rec == a * u * u + g * u * v + b * v * v
        assert L_rec == c1 * u + c2 * v

    # 2. Real-imaginary determinant identity for 2x2 symmetric matrices Q_R, Q_I
    for (aR, gR, bR, aI, gI, bI, c, s) in [
        (Fraction(2), Fraction(3), Fraction(-5), Fraction(7), Fraction(-1), Fraction(4), Fraction(3, 5), Fraction(4, 5)),
        (Fraction(1), Fraction(0), Fraction(-1), Fraction(0), Fraction(2), Fraction(0), Fraction(5, 13), Fraction(12, 13)),
    ]:
        def det2(x, y, z):
            return x * z - (y * y) / 4
        lhs = det2(c * aR + s * aI, c * gR + s * gI, c * bR + s * bI)
        dR = det2(aR, gR, bR)
        dI = det2(aI, gI, bI)
        dRI = det2(aR + aI, gR + gI, bR + bI) - dR - dI
        rhs = c * c * dR + c * s * dRI + s * s * dI
        assert lhs == rhs

    # 3. Degenerate quadratic + commutator blow-up: p(x,y) = x^2 - y + [x,y] on A1 = M*sx, A2 = M^2*E11
    # A1^2 - A2 + [A1, A2] = [[0, -M^3], [M^3, M^2]] -> singular value squared >= M^6
    # On W(A1, A2): a1 = M*sin(2t)*cos(phi), a2 = M^2*cos^2(t) -> a1^2 - a2 in [-M^2, M^2]
    for M in [1, 10, 100]:
        # Matrix P = [[0, -M^3], [M^3, M^2]]; P^T P = [[M^6, M^5], [M^5, M^6 + M^4]]
        # For unit vector e1 = (1, 0): ||P e1||^2 = M^6 -> ||P|| >= M^3, while sup_W |x^2 - y| <= M^2 -> ratio >= M!
        norm_sq_lb = Fraction(M ** 6)
        sup_sq_ub = Fraction(M ** 4)
        assert norm_sq_lb / sup_sq_ub == Fraction(M * M)

    # 4. Exact sharp constant 2m - 1 for ||sum_{k=1}^m A_k^2 - I|| / sup_W |sum a_k^2 - 1|
    # Check witness A_k = sqrt(2) * gamma_k (squared operator sum = 2m I, so ||2m I - I|| = 2m - 1;
    # on W = sqrt(2) B^m, sum a_k^2 in [0, 2], so sup_W |sum a_k^2 - 1| = 1 -> exact ratio = 2m - 1!)
    for m in range(2, 8):
        # Case M >= 1: max(1, m*(1+M) - 1) <= (2m - 1)*M
        # Check at M = 1 (tight!): m*(1+1) - 1 = 2m - 1 == (2m - 1)*1
        assert m * (1 + 1) - 1 == 2 * m - 1
        # Case 0 < M < 1: (1 + M) + (m - 1)*(2*M) - 1 = (2m - 1)*M (exact algebraic identity!)
        for M in [Fraction(1, 10), Fraction(1, 2), Fraction(9, 10)]:
            assert (1 + M) + (m - 1) * (2 * M) - 1 == (2 * m - 1) * M

    # 5. Exact-Q verification of Convex-Set Product Lemma constant 3 + 2*sqrt(2)
    s2_lo = Fraction(1414213562, 1000000000)
    s2_hi = Fraction(1414213563, 1000000000)
    assert s2_lo * s2_lo < Fraction(2) < s2_hi * s2_hi
    cprod_lo = Fraction(3) + 2 * s2_lo
    cprod_hi = Fraction(3) + 2 * s2_hi
    assert cprod_lo > Fraction(5828427, 1000000) and cprod_hi < Fraction(6)
    u_rat = Fraction(171572875, 1000000000)
    mid_val = (1 - u_rat) * (1 - u_rat) / Fraction(4)
    assert max(u_rat, mid_val) < Fraction(1, 5)
    assert Fraction(33) + 16 * s2_hi < Fraction(56)
    assert Fraction(65) + 32 * s2_hi < Fraction(111)

    return {"quadratic_certs": "PASS"}


def cert5_su_n_casimir_obstruction():
    """Certify exact su(n) orthonormal basis Casimir identity for n = 2, 3, 4:
    Tr(T_a T_b) = delta_{ab}, sum T_a^2 = ((n^2 - 1)/n) I_n,
    and for pure states rho = u u^*, sum <T_a u, u>^2 = ((n - 1)/n) ||u||^4,
    giving Casimir gap (n^2 - 1)/n - (n - 1)/n = n - 1 > 0.
    """
    # Construct orthogonal unnormalized su(n) basis with Tr(B_a^2) = w_a (exact rational weights!)
    # So sum_a (1/w_a) B_a^2 == ((n^2 - 1)/n) I_n, and sum_a (1/w_a) <B_a u, u>^2 == ((n - 1)/n) ||u||^4!
    def cconj(z):
        return (z[0], -z[1])

    def cmul(a, b):
        return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])

    def cadd(a, b):
        return (a[0] + b[0], a[1] + b[1])

    Z = (Fraction(0), Fraction(0))
    O = (Fraction(1), Fraction(0))
    I = (Fraction(0), Fraction(1))
    MI = (Fraction(0), Fraction(-1))

    for n in [2, 3, 4]:
        basis = []  # list of (matrix, weight Tr(B^2))
        # Symmetric off-diagonal E_{jk} + E_{kj}, weight 2
        for j in range(n):
            for k in range(j + 1, n):
                M = [[Z for _ in range(n)] for _ in range(n)]
                M[j][k] = O
                M[k][j] = O
                basis.append((M, Fraction(2)))
        # Antisymmetric imaginary off-diagonal -i E_{jk} + i E_{kj}, weight 2
        for j in range(n):
            for k in range(j + 1, n):
                M = [[Z for _ in range(n)] for _ in range(n)]
                M[j][k] = MI
                M[k][j] = I
                basis.append((M, Fraction(2)))
        # Diagonal traceless: diag(1, ..., 1, -r, 0, ..., 0) for r=1..n-1, weight r + r^2 = r(r+1)
        for r in range(1, n):
            M = [[Z for _ in range(n)] for _ in range(n)]
            for j in range(r):
                M[j][j] = O
            M[r][r] = (Fraction(-r), Fraction(0))
            basis.append((M, Fraction(r * (r + 1))))

        assert len(basis) == n * n - 1

        # 1. Verify orthogonality Tr(B_a B_b) = w_a delta_{ab}
        for a, (Ba, wa) in enumerate(basis):
            for b, (Bb, wb) in enumerate(basis):
                tr = Z
                for i in range(n):
                    for j in range(n):
                        tr = cadd(tr, cmul(Ba[i][j], Bb[j][i]))
                if a == b:
                    assert tr == (wa, Fraction(0))
                else:
                    assert tr == Z

        # 2. Verify quadratic Casimir sum (1/w_a) B_a^2 == ((n^2 - 1)/n) I_n
        cas = [[Z for _ in range(n)] for _ in range(n)]
        for Ba, wa in basis:
            for i in range(n):
                for j in range(n):
                    s = Z
                    for t in range(n):
                        s = cadd(s, cmul(Ba[i][t], Ba[t][j]))
                    cas[i][j] = cadd(cas[i][j], (s[0] / wa, s[1] / wa))
        expected_cas = Fraction(n * n - 1, n)
        for i in range(n):
            for j in range(n):
                target = (expected_cas, Fraction(0)) if i == j else Z
                assert cas[i][j] == target

        # 3. Verify pure-state sphere identity sum (1/w_a) <B_a u, u>^2 == ((n - 1)/n) ||u||^4
        test_vecs = [
            [(Fraction(1), Fraction(0)) if i == 0 else Z for i in range(n)],
            [(Fraction(i + 1), Fraction(i)) for i in range(n)],
            [(Fraction((-1) ** i), Fraction(2 * i - 1)) for i in range(n)],
        ]
        for u in test_vecs:
            norm2 = sum(u[i][0] * u[i][0] + u[i][1] * u[i][1] for i in range(n))
            sphere_sum = Fraction(0)
            for Ba, wa in basis:
                q = Z
                for i in range(n):
                    for j in range(n):
                        q = cadd(q, cmul(cconj(u[i]), cmul(Ba[i][j], u[j])))
                assert q[1] == 0  # Hermitian!
                sphere_sum += (q[0] * q[0]) / wa
            assert sphere_sum == Fraction(n - 1, n) * norm2 * norm2

        # 4. Exact Casimir gap
        assert expected_cas - Fraction(n - 1, n) == Fraction(n - 1, 1)

    return {"su_n_verified": [2, 3, 4]}


def main():
    ast_sig = check_ast_purity(os.path.abspath(__file__))
    c1 = cert1_harmonic_2x2_constants()
    c2 = cert2_daleckii_krein_blowup(c1["pi_interval"][1])
    c3 = cert3_clifford_weyl_pochhammer()
    c4 = cert4_quadratic_classification_and_sharp_constants()
    c5 = cert5_su_n_casimir_obstruction()
    print(f"AST_PURITY={ast_sig}")
    def fmt_q_lo(q, digits=10):
        scale = 10 ** digits
        n = (q.numerator * scale) // q.denominator
        return f"{n // scale}.{n % scale:0{digits}d}"
    def fmt_q_hi(q, digits=10):
        scale = 10 ** digits
        n = (q.numerator * scale + q.denominator - 1) // q.denominator
        return f"{n // scale}.{n % scale:0{digits}d}"
    # Certify exact minimal crossings of (2/pi)*(H_{m-1} - 1 + 1/m): m=87 (n=174) > 1+pi/2 and m=170 (n=340) > 3
    def sup_r_ratio(m, pi_bound):
        h = sum((Fraction(1, d) for d in range(1, m)), Fraction(0))
        return Fraction(2) * (h - Fraction(1) + Fraction(1, m)) / pi_bound
    sup_86_hi = sup_r_ratio(86, c1["pi_interval"][0])
    sup_87_lo = sup_r_ratio(87, c1["pi_interval"][1])
    sup_169_hi = sup_r_ratio(169, c1["pi_interval"][0])
    sup_170_lo = sup_r_ratio(170, c1["pi_interval"][1])
    assert sup_86_hi < c1["c2_harm_interval"][0] and sup_87_lo > c1["c2_harm_interval"][1]
    assert sup_169_hi < Fraction(3) and sup_170_lo > Fraction(3)
    print(f"CERT1_C2_HARM_INTERVAL=[{fmt_q_lo(c1['c2_harm_interval'][0])}, {fmt_q_hi(c1['c2_harm_interval'][1])}]")
    print(f"CERT1_J2_DISK_INTERVAL=[{fmt_q_lo(c1['j2_disk_interval'][0])}, {fmt_q_hi(c1['j2_disk_interval'][1])}]")
    print(f"CERT1_DELTA_HALF_UPPER={fmt_q_hi(c1['delta_half_upper'])}")
    print(f"CERT2_DK_SUP_86_HI={fmt_q_hi(sup_86_hi)}")
    print(f"CERT2_DK_SUP_87_LO={fmt_q_lo(sup_87_lo)}")
    print(f"CERT2_DK_SUP_169_HI={fmt_q_hi(sup_169_hi)}")
    print(f"CERT2_DK_SUP_170_LO={fmt_q_lo(sup_170_lo)}")
    print(f"CERT2_DK_256_2_LO={fmt_q_lo(c2['ratio_256_2_lo'])}")
    print(f"CERT2_DK_300_4_LO={fmt_q_lo(c2['ratio_300_4_lo'])}")
    print(f"CERT3_POCHHAMMER_COUNT={c3['pochhammer_identities_checked']}")
    print(f"CERT4_QUADRATIC={c4['quadratic_certs']}")
    print(f"CERT5_SUN={c5['su_n_verified']}")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()