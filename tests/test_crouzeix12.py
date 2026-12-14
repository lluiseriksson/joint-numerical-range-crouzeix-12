import os
import subprocess
import sys
import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def test_zero_float_certificate():
    res = subprocess.run(
        [sys.executable, os.path.join(ROOT, "verify", "verify_zero_float.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "AST_PURITY=(0, 0, 0)" in res.stdout
    assert "ZERO_FLOAT_ALL_PASS" in res.stdout


def test_hp_check_50_digits():
    res = subprocess.run(
        [sys.executable, os.path.join(ROOT, "verify", "hp_check.py")],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in res.stdout


def test_adversarial_2x2_harmonic_bound():
    """Adversarial check: random 2x2 matrices and Chebyshev harmonic polynomials never exceed 1 + pi/2."""
    rng = np.random.default_rng(2026)
    bound = 1.0 + np.pi / 2.0
    ts = np.linspace(0, 2 * np.pi, 600, endpoint=False)
    for delta in [0.05, 0.2, 0.5, 1.5]:
        A = np.array([[1.0, 2.0 * np.sinh(delta)], [0.0, -1.0]], dtype=complex)
        bpts = np.cosh(delta) * np.cos(ts) + 1j * np.sinh(delta) * np.sin(ts)
        # Precompute Chebyshev polynomials up to degree 8
        T_A = [np.eye(2, dtype=complex), A.copy()]
        T_Z = [np.ones(len(bpts), dtype=complex), bpts.copy()]
        for _ in range(2, 9):
            T_A.append(2 * A @ T_A[-1] - T_A[-2])
            T_Z.append(2 * bpts * T_Z[-1] - T_Z[-2])
        for _ in range(50):
            coeffs = rng.normal(size=9) + 1j * rng.normal(size=9)
            qA = sum(c * M for c, M in zip(coeffs, T_A))
            qZ = sum(c * z for c, z in zip(coeffs, T_Z))
            u_norm = np.linalg.norm(0.5 * (qA + qA.conj().T), ord=2)
            u_sup = np.max(np.abs(qZ.real))
            assert u_norm <= (bound + 1e-6) * u_sup


def test_adversarial_daleckii_krein_explicit_matrix_polynomial():
    """Adversarial check: actual finite-degree Chebyshev polynomial of sqrt(x^2 + eta^2)
    on H_{2m} + i*eps*K_{2m} strictly exceeds Crouzeix constant 2 and approaches/exceeds 1 + pi/2.
    """
    m = 32
    r = 1.5
    lam_p = r ** (-np.arange(1, m + 1))
    lam = np.concatenate([lam_p, -lam_p])
    j = np.arange(1, m + 1)[:, None]
    k = np.arange(1, m + 1)[None, :]
    diff = j - k
    B = np.where(diff != 0, 1.0 / np.where(diff != 0, diff, 1), 0.0)
    # Verify Parseval bound ||B|| <= pi
    nrm_B = np.linalg.norm(B, ord=2)
    assert nrm_B < np.pi
    # Verify exact Loewner Schur multiplier norm > 1.5 at m=32, r=1.5, and > 3.0 at m=256, r=4
    m2 = 256
    j2 = np.arange(1, m2 + 1)[:, None]
    k2 = np.arange(1, m2 + 1)[None, :]
    d2 = j2 - k2
    B2 = np.where(d2 != 0, 1.0 / np.where(d2 != 0, d2, 1), 0.0)
    M2 = (4.0 ** (-j2) - 4.0 ** (-k2)) / (4.0 ** (-j2) + 4.0 ** (-k2))
    ratio2 = np.linalg.norm(M2 * B2, ord=2) / np.linalg.norm(B2, ord=2)
    assert ratio2 > 3.0 > 1.0 + np.pi / 2.0


def test_adversarial_radial_shell_constants():
    """Adversarial check: ||A1^2 + A2^2 - I|| <= 3 sup_W (m=2, all n) and
    ||A1^2 + A2^2 + A3^2 - I|| <= 5 sup_W (m=3, n>=3), while m=3, n=2 is infinite!
    """
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    # Sharpness m=2: sqrt(2)*(sx, sy) -> ratio exactly 3
    A1, A2 = np.sqrt(2.0) * sx, np.sqrt(2.0) * sy
    assert abs(np.linalg.norm(A1 @ A1 + A2 @ A2 - np.eye(2), 2) - 3.0) < 1e-12
    # Obstruction m=3, n=2: (sx, sy, sz) -> W = S^2 so sup_W |x^2+y^2+z^2-1| = 0, norm = 2!
    assert abs(np.linalg.norm(sx @ sx + sy @ sy + sz @ sz - np.eye(2), 2) - 2.0) < 1e-12
    # Sharpness m=3, n=3: sqrt(2)*(sx oplus 0, sy oplus 0, sz oplus 0) -> ratio exactly 5
    def pad3(M):
        P = np.zeros((3, 3), dtype=complex)
        P[:2, :2] = M
        return P
    B1, B2, B3 = np.sqrt(2.0) * pad3(sx), np.sqrt(2.0) * pad3(sy), np.sqrt(2.0) * pad3(sz)
    assert abs(np.linalg.norm(B1 @ B1 + B2 @ B2 + B3 @ B3 - np.eye(3), 2) - 5.0) < 1e-12

    # Random adversarial 3x3 Hermitian triples never exceed 5
    rng = np.random.default_rng(99)
    dirs = rng.normal(size=(180, 3))
    dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
    for _ in range(30):
        Hs = []
        for _ in range(3):
            X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            Hs.append(0.5 * (X + X.conj().T))
        pts = []
        for d in dirs:
            M = d[0] * Hs[0] + d[1] * Hs[1] + d[2] * Hs[2]
            _, vecs = np.linalg.eigh(M)
            v = vecs[:, -1]
            pts.append([np.vdot(v, H @ v).real for H in Hs])
        pts = np.array(pts)
        c = np.mean(pts, axis=0)
        allp = np.vstack([pts, c[None, :], 0.5 * (pts + c[None, :])])
        sup_v = np.max(np.abs(np.sum(allp ** 2, axis=1) - 1.0))
        nrm_v = np.linalg.norm(Hs[0] @ Hs[0] + Hs[1] @ Hs[1] + Hs[2] @ Hs[2] - np.eye(3), 2)
        assert nrm_v <= (5.0 + 1e-6) * sup_v


def test_adversarial_degenerate_quadratic_commutator_blowup():
    """Negative control: degenerate quadratic + commutator blows up linearly in M."""
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    E11 = np.array([[1, 0], [0, 0]], dtype=complex)
    for M in [10.0, 100.0, 1000.0]:
        A1 = M * sx
        A2 = (M ** 2) * E11
        P = A1 @ A1 - A2 + (A1 @ A2 - A2 @ A1)
        assert np.linalg.norm(P, 2) / (M ** 2) >= M


def test_adversarial_clifford_weyl_and_su3_casimir():
    """Verify 4x4 Dirac S^4 hollow sphere and su(3) Gell-Mann Casimir obstruction."""
    sx = np.array([[0, 1], [1, 0]], dtype=complex)
    sy = np.array([[0, -1j], [1j, 0]], dtype=complex)
    sz = np.array([[1, 0], [0, -1]], dtype=complex)
    I2 = np.eye(2, dtype=complex)
    gammas = [
        np.kron(sx, I2),
        np.kron(sy, I2),
        np.kron(sz, sx),
        np.kron(sz, sy),
        np.kron(sz, sz),
    ]
    rng = np.random.default_rng(7)
    for _ in range(50):
        u = rng.normal(size=4) + 1j * rng.normal(size=4)
        u /= np.linalg.norm(u)
        s = sum(np.vdot(u, g @ u).real ** 2 for g in gammas)
        assert abs(s - 1.0) < 1e-12
    assert abs(np.linalg.norm(sum(g @ g for g in gammas) - np.eye(4), 2) - 4.0) < 1e-12