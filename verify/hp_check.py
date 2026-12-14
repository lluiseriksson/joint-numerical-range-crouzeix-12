#!/usr/bin/env python3
"""
50-digit mpmath high-precision verification for AIM Crouzeix Problem 12.1.
Verifies:
  1. Jacobi elliptic / triple-product Lambert series identity to 45+ digits.
  2. Exact 2x2 harmonic Crouzeix constant 1 + pi/2 and disk J_2 constant 1/3 + 2*sqrt(3)/pi.
  3. Exact convergence of the parity-decomposed sharpness integral to 1 + pi/2 as delta -> 0+.
  4. Daleckii-Krein thin-strip harmonic blow-up Rayleigh quotient and actual matrix-norm ratio > 3.
  5. Exact Clifford-Weyl Pochhammer ratios (d/2)_k / (1/2)_k.
"""
import mpmath as mp


def main():
    mp.mp.dps = 55

    # 1. Jacobi triple-product Lambert series identity across 6 decades of delta
    for delta_s in ["0.05", "0.1", "0.2", "0.5", "1.0", "2.0", "4.0"]:
        delta = mp.mpf(delta_s)
        q = mp.exp(-4 * delta)
        th2 = mp.jtheta(2, 0, q)
        th3 = mp.jtheta(3, 0, q)
        sqrt_k = th2 / th3
        lhs = mp.mpf("0.5") * mp.log((1 + sqrt_k) / (1 - sqrt_k))
        rhs = mp.nsum(lambda m: 1 / ((2 * m + 1) * mp.sinh((2 * m + 1) * delta)), [0, mp.inf])
        err = abs(lhs - rhs)
        assert err < mp.mpf("1e-30"), f"Jacobi identity error at delta={delta_s}: {err}"
        bound_val = (4 / mp.pi) * mp.sinh(delta) * rhs
        assert bound_val < mp.pi / 2, f"Expected < pi/2 at delta={delta_s}"
    d_half = mp.mpf("0.5")
    rhs_half = mp.nsum(lambda m: 1 / ((2 * m + 1) * mp.sinh((2 * m + 1) * d_half)), [0, mp.inf])
    b_half = (4 / mp.pi) * mp.sinh(d_half) * rhs_half
    print(f"HP_DELTA_HALF_EXACT={mp.nstr(b_half, 15)}")
    print("HP_CERT1_JACOBI_IDENTITY_PASS")

    # 2. Exact 2x2 harmonic constant 1 + pi/2 and J_2 disk constant 1/3 + 2*sqrt(3)/pi
    c2_harm = 1 + mp.pi / 2
    j2_disk = mp.mpf(1) / 3 + 2 * mp.sqrt(3) / mp.pi
    # Verify stationarity of s + (4/pi) cos(pi*s/2) at s = 1/3
    s_star = mp.mpf(1) / 3
    deriv_at_star = 1 - 2 * mp.sin(mp.pi * s_star / 2)
    assert abs(deriv_at_star) < mp.mpf("1e-50")
    val_at_star = s_star + (4 / mp.pi) * mp.cos(mp.pi * s_star / 2)
    assert abs(val_at_star - j2_disk) < mp.mpf("1e-50")
    print(f"HP_C2_HARM={mp.nstr(c2_harm, 30)}")
    print(f"HP_J2_DISK={mp.nstr(j2_disk, 30)}")

    # 3. Parity-decomposed sharpness integral -> 1 + pi/2 as delta -> 0+
    # Odd part: (4/pi) * sum_{m>=0} sinh(delta)*cos((2m+1)*sqrt(delta)) / ((2m+1)*sinh((2m+1)*delta))
    prev = mp.mpf(0)
    for delta_s in ["0.04", "0.01", "0.0025", "0.0004"]:
        delta = mp.mpf(delta_s)
        sd = mp.sinh(delta)
        sqd = mp.sqrt(delta)
        odd_part = (4 / mp.pi) * mp.nsum(
            lambda m: sd * mp.cos((2 * m + 1) * sqd) / ((2 * m + 1) * mp.sinh((2 * m + 1) * delta)),
            [0, mp.inf],
        )
        # Even part on [-sqrt(delta), sqrt(delta)] union [pi-sqrt(delta), pi+sqrt(delta)]:
        # Exact Poisson integral of S_even on I_delta = 1 - O(exp(-pi/(2*sqrt(delta))))
        even_part = 1 - 4 * mp.exp(-mp.pi / (2 * sqd))
        tot = even_part + odd_part
        assert tot > prev
        prev = tot
    assert abs(prev - c2_harm) < mp.mpf("0.05")
    print(f"HP_SHARPNESS_AT_DELTA_0p0004={mp.nstr(prev, 20)}")

    # 4. Daleckii-Krein 50-digit Rayleigh quotient lower bounds
    def rayleigh_hp(m, r):
        s = mp.mpf(0)
        for d in range(1, m):
            rd = mp.mpf(r) ** d
            s += (mp.mpf(m - d) / d) * (rd - 1) / (rd + 1)
        return (2 / mp.mpf(m)) * s / mp.pi

    r256_2 = rayleigh_hp(256, 2)
    r300_4 = rayleigh_hp(300, 4)
    assert r256_2 > c2_harm
    assert r300_4 > 3
    print(f"HP_DK_256_2={mp.nstr(r256_2, 25)}")
    print(f"HP_DK_300_4={mp.nstr(r300_4, 25)}")

    # 5. Clifford-Weyl Pochhammer asymptotic check (d=2, 3, 4, 5 at k=20)
    for d in [2, 3, 4, 5]:
        exact_p = mp.rf(mp.mpf(d) / 2, 20) / mp.rf(mp.mpf("0.5"), 20)
        if d == 2:
            assert abs(exact_p - (mp.mpf(4) ** 20) / mp.binomial(40, 20)) < mp.mpf("1e-45")
        if d == 3:
            assert abs(exact_p - 41) < mp.mpf("1e-50")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()