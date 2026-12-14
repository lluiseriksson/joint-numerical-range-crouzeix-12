namespace JointNR

/-!
# Pure `Init`-only Formalization of Core Algebraic and Combinatorial Identities
for AIM Crouzeix Workshop Problem 12.1 (Joint Numerical Range).

Every theorem depends solely on Lean 4.36.0 `Init`, with zero `sorry`,
zero `admit`, zero `native_decide`, and axioms contained in `{propext, Quot.sound}`
(zero `Classical.choice`).
-/

-- ============================================================================
-- Helper constructive integer arithmetic lemmas (zero Classical.choice)
-- ============================================================================

private theorem int_sq_expand (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]
  have h2 : a * b + a * b = 2 * (a * b) := by
    rw [Int.two_mul]
  rw [Int.add_assoc (a * a) (a * b) (a * b + b * b),
      ← Int.add_assoc (a * b) (a * b) (b * b), h2, ← Int.add_assoc]

private theorem int_sub_sq_expand (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_eq_add_neg, int_sq_expand, Int.mul_neg, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_neg, ← Int.sub_eq_add_neg]

private theorem int_four_mul_add (a b : Int) :
    (a + b) * (a + b) - (a - b) * (a - b) = 4 * (a * b) := by
  rw [int_sq_expand, int_sub_sq_expand]
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add, Int.neg_neg]
  have h1 : a * a + 2 * (a * b) + b * b + (-(a * a) + 2 * (a * b) + -(b * b)) =
      (a * a + -(a * a)) + (b * b + -(b * b)) + (2 * (a * b) + 2 * (a * b)) := by
    ac_rfl
  rw [h1, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add,
      ← Int.add_mul]
  rfl

-- ============================================================================
-- 1. Odd-power dominance (core termwise inequality for sinh((2m+1)d) >= (2m+1)sinh(d))
-- ============================================================================

theorem nat_pow_ge_base (a : Nat) (ha : 1 <= a) : ∀ k : Nat, a <= a ^ (k + 1)
  | 0 => by simp
  | k + 1 => by
    have ih := nat_pow_ge_base a ha k
    have hmul : a * 1 <= a ^ (k + 1) * a := Nat.mul_le_mul ih ha
    simpa [Nat.pow_succ, Nat.mul_one] using hmul

theorem odd_power_dominance (m j : Nat) : (2 * m + 1) <= (2 * m + 1) ^ (2 * j + 1) :=
  nat_pow_ge_base (2 * m + 1) (Nat.succ_le_succ (Nat.zero_le _)) (2 * j)

-- ============================================================================
-- 2. Exact Daleckii-Krein polynomial divided-difference telescoping identity
-- ============================================================================

def divDiffSum (a b : Int) : Nat -> Int
  | 0 => 0
  | r + 1 => a ^ r + b * divDiffSum a b r

theorem daleckii_krein_telescope (a b : Int) :
    ∀ r : Nat, divDiffSum a b r * (a - b) = a ^ r - b ^ r
  | 0 => by simp [divDiffSum]
  | r + 1 => by
    have ih := daleckii_krein_telescope a b r
    change (a ^ r + b * divDiffSum a b r) * (a - b) = a ^ (r + 1) - b ^ (r + 1)
    rw [Int.add_mul, Int.mul_assoc, ih, Int.mul_sub, Int.mul_sub, Int.pow_succ, Int.pow_succ]
    rw [Int.mul_comm (b ^ r) b, Int.mul_comm (a ^ r) b]
    rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
    have h : a ^ r * a + -(b * a ^ r) + (b * a ^ r + -(b * b ^ r)) =
        (b * a ^ r + -(b * a ^ r)) + (a ^ r * a + -(b * b ^ r)) := by
      ac_rfl
    rw [h, Int.add_right_neg, Int.zero_add]

-- ============================================================================
-- 3. Exact Lagrange quadratic decoupling (Theorem 3)
--    Given p(t) = c0 + t*L + t^2*q2, set p0 = 4*p(0), p1 = 4*p(1/2), p2 = 4*p(1).
-- ============================================================================

theorem lagrange_decouple_q2 (c0 L q2 : Int) :
    (4 * c0 + 4 * L + 4 * q2) - 2 * (4 * c0 + 2 * L + q2) + 4 * c0 = 2 * q2 := by
  rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
  change (4 * c0 + 4 * L + 4 * q2) - (8 * c0 + 4 * L + 2 * q2) + 4 * c0 = 2 * q2
  rw [Int.sub_eq_add_neg, Int.neg_add, Int.neg_add]
  have h : 4 * c0 + 4 * L + 4 * q2 + (-(8 * c0) + -(4 * L) + -(2 * q2)) + 4 * c0 =
      ((4 * c0 + 4 * c0) + -(8 * c0)) + (4 * L + -(4 * L)) + (4 * q2 + -(2 * q2)) := by
    ac_rfl
  rw [h, ← Int.add_mul, Int.add_right_neg, Int.add_zero]
  have h8 : (4 + 4 : Int) * c0 + -(8 * c0) = 0 := by
    change 8 * c0 + -(8 * c0) = 0
    exact Int.add_right_neg _
  rw [h8, Int.zero_add]
  have h2 : 4 * q2 + -(2 * q2) = (4 + -2) * q2 := by
    rw [Int.add_mul, Int.neg_mul]
  rw [h2]
  rfl

theorem lagrange_decouple_L (c0 L q2 : Int) :
    4 * (4 * c0 + 2 * L + q2) - (4 * c0 + 4 * L + 4 * q2) - 3 * (4 * c0) = 4 * L := by
  rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
  change (16 * c0 + 8 * L + 4 * q2) - (4 * c0 + 4 * L + 4 * q2) - 12 * c0 = 4 * L
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_add]
  have h : 16 * c0 + 8 * L + 4 * q2 + (-(4 * c0) + -(4 * L) + -(4 * q2)) + -(12 * c0) =
      (16 * c0 + (-(4 * c0) + -(12 * c0))) + (8 * L + -(4 * L)) + (4 * q2 + -(4 * q2)) := by
    ac_rfl
  rw [h, Int.add_right_neg, Int.add_zero]
  have hc : 16 * c0 + (-(4 * c0) + -(12 * c0)) = (16 + (-4 + -12)) * c0 := by
    rw [Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
  rw [hc]
  have hc0 : (16 + (-4 + -12) : Int) * c0 = 0 := by simp
  rw [hc0, Int.zero_add]
  have hL : 8 * L + -(4 * L) = (8 + -4) * L := by
    rw [Int.add_mul, Int.neg_mul]
  rw [hL]
  rfl

theorem lagrange_upper_q2 (c0 L q2 M : Int)
    (h0 : c0 <= M)
    (h1 : -4 * M <= 4 * c0 + 2 * L + q2)
    (h2 : c0 + L + q2 <= M) :
    2 * q2 <= 16 * M := by
  have heq := lagrange_decouple_q2 c0 L q2
  rw [← heq]
  have ha : 4 * c0 + 4 * L + 4 * q2 <= 4 * M := by
    have := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) <= 4 by decide)
    simpa [Int.mul_add] using this
  have hb : -(2 * (4 * c0 + 2 * L + q2)) <= 8 * M := by
    have := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) <= 2 by decide)
    have hneg := Int.neg_le_neg this
    simpa [Int.mul_neg, Int.neg_mul, ← Int.mul_assoc] using hneg
  have hc : 4 * c0 <= 4 * M := Int.mul_le_mul_of_nonneg_left h0 (show (0 : Int) <= 4 by decide)
  rw [Int.sub_eq_add_neg]
  have hsum := Int.add_le_add (Int.add_le_add ha hb) hc
  have h16 : (4 * M + 8 * M) + 4 * M = 16 * M := by
    rw [← Int.add_mul, ← Int.add_mul]; rfl
  rwa [h16] at hsum

theorem lagrange_upper_L (c0 L q2 M : Int)
    (h0 : -M <= c0)
    (h1 : 4 * c0 + 2 * L + q2 <= 4 * M)
    (h2 : -M <= c0 + L + q2) :
    4 * L <= 32 * M := by
  have heq := lagrange_decouple_L c0 L q2
  rw [← heq]
  have ha : 4 * (4 * c0 + 2 * L + q2) <= 16 * M := by
    have := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) <= 4 by decide)
    simpa [← Int.mul_assoc] using this
  have hb : -(4 * c0 + 4 * L + 4 * q2) <= 4 * M := by
    have := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) <= 4 by decide)
    have hneg := Int.neg_le_neg this
    simpa [Int.mul_add, Int.mul_neg, Int.neg_mul] using hneg
  have hc : -(3 * (4 * c0)) <= 12 * M := by
    have := Int.mul_le_mul_of_nonneg_left h0 (show (0 : Int) <= 12 by decide)
    have hneg := Int.neg_le_neg this
    simpa [Int.mul_neg, Int.neg_mul, ← Int.mul_assoc] using hneg
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  have hsum := Int.add_le_add (Int.add_le_add ha hb) hc
  have h32 : (16 * M + 4 * M) + 12 * M = 32 * M := by
    rw [← Int.add_mul, ← Int.add_mul]; rfl
  rwa [h32] at hsum

-- ============================================================================
-- 4. Exact 2x2 real-imaginary quadratic form determinant identity (Theorem 3)
-- ============================================================================

def det2 (a g b : Int) : Int := a * b - g * g

theorem real_imag_det_identity (ar gr br ai gi bi c s : Int) :
    det2 (c * ar + s * ai) (c * gr + s * gi) (c * br + s * bi) =
      c * c * det2 ar gr br
      + c * s * (det2 (ar + ai) (gr + gi) (br + bi) - det2 ar gr br - det2 ai gi bi)
      + s * s * det2 ai gi bi := by
  simp only [det2]
  have hcross : (ar + ai) * (br + bi) - (gr + gi) * (gr + gi) - (ar * br - gr * gr) - (ai * bi - gi * gi) =
      ar * bi + ai * br - 2 * (gr * gi) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, int_sq_expand]
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
    have h : ar * br + ar * bi + (ai * br + ai * bi) + (-(gr * gr) + -(2 * (gr * gi)) + -(gi * gi)) +
        (-(ar * br) + gr * gr) + (-(ai * bi) + gi * gi) =
        (ar * br + -(ar * br)) + (ai * bi + -(ai * bi)) + (gr * gr + -(gr * gr)) +
        (gi * gi + -(gi * gi)) + (ar * bi + ai * br + -(2 * (gr * gi))) := by
      ac_rfl
    rw [h, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg]
    simp
  rw [hcross]
  rw [Int.add_mul, Int.mul_add, Int.mul_add, int_sq_expand]
  simp only [Int.mul_add, Int.sub_eq_add_neg, Int.neg_add, Int.mul_neg]
  have t1 : c * ar * (c * br) = c * c * (ar * br) := by ac_rfl
  have t2 : c * ar * (s * bi) = c * s * (ar * bi) := by ac_rfl
  have t3 : s * ai * (c * br) = c * s * (ai * br) := by ac_rfl
  have t4 : s * ai * (s * bi) = s * s * (ai * bi) := by ac_rfl
  have t5 : c * gr * (c * gr) = c * c * (gr * gr) := by ac_rfl
  have t6 : 2 * (c * gr * (s * gi)) = c * s * (2 * (gr * gi)) := by ac_rfl
  have t7 : s * gi * (s * gi) = s * s * (gi * gi) := by ac_rfl
  rw [t1, t2, t3, t4, t5, t6, t7]
  ac_rfl

-- ============================================================================
-- 5. Exact degenerate quadratic commutator blow-up norm identity (Theorem 3)
-- ============================================================================

theorem commutator_witness_norm_sq (kappa M : Int) :
    (kappa * M * M * M) * (kappa * M * M * M) = (kappa * kappa) * (M * M * M * M * M * M) := by
  ac_rfl

-- ============================================================================
-- 6. Exact Bloch sphere (Pauli S^2) and 4x4 Dirac S^4 hollow-sphere identities
-- ============================================================================

theorem lagrange_2d_identity (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) + (a * d - b * c) * (a * d - b * c) =
      (a * a + b * b) * (c * c + d * d) := by
  rw [int_sq_expand, int_sub_sq_expand]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  simp only [Int.sub_eq_add_neg]
  have t1 : a * c * (a * c) = a * a * (c * c) := by ac_rfl
  have t2 : b * d * (b * d) = b * b * (d * d) := by ac_rfl
  have t3 : a * d * (a * d) = a * a * (d * d) := by ac_rfl
  have t4 : b * c * (b * c) = b * b * (c * c) := by ac_rfl
  have t5 : 2 * (a * d * (b * c)) = 2 * (a * c * (b * d)) := by ac_rfl
  rw [t1, t2, t3, t4, t5]
  have h : a * a * (c * c) + 2 * (a * c * (b * d)) + b * b * (d * d) +
      (a * a * (d * d) + -(2 * (a * c * (b * d))) + b * b * (c * c)) =
      (2 * (a * c * (b * d)) + -(2 * (a * c * (b * d)))) +
      (a * a * (c * c) + a * a * (d * d) + (b * b * (c * c) + b * b * (d * d))) := by
    ac_rfl
  rw [h, Int.add_right_neg, Int.zero_add]

theorem bloch_sphere_identity (a b c d : Int) :
    let x := 2 * (a * c + b * d)
    let y := 2 * (a * d - b * c)
    let z := (a * a + b * b) - (c * c + d * d)
    let n2 := a * a + b * b + c * c + d * d
    x * x + y * y + z * z = n2 * n2 := by
  dsimp only
  have hxy : 2 * (a * c + b * d) * (2 * (a * c + b * d)) +
      2 * (a * d - b * c) * (2 * (a * d - b * c)) =
      4 * ((a * a + b * b) * (c * c + d * d)) := by
    have e1 : 2 * (a * c + b * d) * (2 * (a * c + b * d)) =
        4 * ((a * c + b * d) * (a * c + b * d)) := by
      have : (2 : Int) * 2 = 4 := rfl
      rw [← this]; ac_rfl
    have e2 : 2 * (a * d - b * c) * (2 * (a * d - b * c)) =
        4 * ((a * d - b * c) * (a * d - b * c)) := by
      have : (2 : Int) * 2 = 4 := rfl
      rw [← this]; ac_rfl
    rw [e1, e2, ← Int.mul_add, lagrange_2d_identity]
  rw [hxy]
  have hsum : a * a + b * b + c * c + d * d = (a * a + b * b) + (c * c + d * d) := by ac_rfl
  rw [hsum]
  have h4 := int_four_mul_add (a * a + b * b) (c * c + d * d)
  rw [← h4, Int.sub_add_cancel]

/-- Inner product identity for two 2-spinors `v1 = (a1+ib1, a2+ib2)` and `v2 = (a3+ib3, a4+ib4)`:
    `b(v1) . b(v2) = 2 |<v1, v2>|^2 - ||v1||^2 ||v2||^2`,
    which immediately implies the exact 4x4 Dirac S^4 hollow-sphere identity. -/
theorem bloch_dot_identity (a1 b1 a2 b2 a3 b3 a4 b4 : Int) :
    let x1 := 2 * (a1 * a2 + b1 * b2)
    let y1 := 2 * (a1 * b2 - b1 * a2)
    let z1 := (a1 * a1 + b1 * b1) - (a2 * a2 + b2 * b2)
    let x2 := 2 * (a3 * a4 + b3 * b4)
    let y2 := 2 * (a3 * b4 - b3 * a4)
    let z2 := (a3 * a3 + b3 * b3) - (a4 * a4 + b4 * b4)
    let re12 := a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4
    let im12 := a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4
    let n1 := a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2
    let n2 := a3 * a3 + b3 * b3 + a4 * a4 + b4 * b4
    x1 * x2 + y1 * y2 + z1 * z2 + n1 * n2 = 2 * (re12 * re12 + im12 * im12) := by
  dsimp only
  have hl1 := lagrange_2d_identity a1 b1 a3 b3
  have hl2 := lagrange_2d_identity a2 b2 a4 b4
  have hcross :
      2 * (a1 * a2 + b1 * b2) * (2 * (a3 * a4 + b3 * b4)) +
      2 * (a1 * b2 - b1 * a2) * (2 * (a3 * b4 - b3 * a4)) =
      4 * ((a1 * a3 + b1 * b3) * (a2 * a4 + b2 * b4) +
           (a1 * b3 - b1 * a3) * (a2 * b4 - b2 * a4)) := by
    have e1 : 2 * (a1 * a2 + b1 * b2) * (2 * (a3 * a4 + b3 * b4)) =
        4 * ((a1 * a2 + b1 * b2) * (a3 * a4 + b3 * b4)) := by
      have : (2 : Int) * 2 = 4 := rfl; rw [← this]; ac_rfl
    have e2 : 2 * (a1 * b2 - b1 * a2) * (2 * (a3 * b4 - b3 * a4)) =
        4 * ((a1 * b2 - b1 * a2) * (a3 * b4 - b3 * a4)) := by
      have : (2 : Int) * 2 = 4 := rfl; rw [← this]; ac_rfl
    rw [e1, e2, ← Int.mul_add]
    apply congrArg (4 * ·)
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    have t1 : a1 * a2 * (a3 * a4) = a1 * a3 * (a2 * a4) := by ac_rfl
    have t2 : a1 * a2 * (b3 * b4) = a1 * b3 * (a2 * b4) := by ac_rfl
    have t3 : b1 * b2 * (a3 * a4) = b1 * a3 * (b2 * a4) := by ac_rfl
    have t4 : b1 * b2 * (b3 * b4) = b1 * b3 * (b2 * b4) := by ac_rfl
    have t5 : a1 * b2 * (a3 * b4) = a1 * a3 * (b2 * b4) := by ac_rfl
    have t6 : a1 * b2 * (b3 * a4) = a1 * b3 * (b2 * a4) := by ac_rfl
    have t7 : b1 * a2 * (a3 * b4) = b1 * a3 * (a2 * b4) := by ac_rfl
    have t8 : b1 * a2 * (b3 * a4) = b1 * b3 * (a2 * a4) := by ac_rfl
    rw [t1, t2, t3, t4, t5, t6, t7, t8]
    ac_rfl
  have hzn :
      ((a1 * a1 + b1 * b1) - (a2 * a2 + b2 * b2)) * ((a3 * a3 + b3 * b3) - (a4 * a4 + b4 * b4)) +
      (a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2) * (a3 * a3 + b3 * b3 + a4 * a4 + b4 * b4) =
      2 * ((a1 * a1 + b1 * b1) * (a3 * a3 + b3 * b3) + (a2 * a2 + b2 * b2) * (a4 * a4 + b4 * b4)) := by
    have hs1 : a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2 = (a1 * a1 + b1 * b1) + (a2 * a2 + b2 * b2) := by ac_rfl
    have hs2 : a3 * a3 + b3 * b3 + a4 * a4 + b4 * b4 = (a3 * a3 + b3 * b3) + (a4 * a4 + b4 * b4) := by ac_rfl
    rw [hs1, hs2]
    generalize a1 * a1 + b1 * b1 = p1
    generalize a2 * a2 + b2 * b2 = p2
    generalize a3 * a3 + b3 * b3 = q1
    generalize a4 * a4 + b4 * b4 = q2
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_add, Int.neg_neg]
    have h : p1 * q1 + -(p2 * q1) + (-(p1 * q2) + p2 * q2) + (p1 * q1 + p2 * q1 + (p1 * q2 + p2 * q2)) =
        (p1 * q2 + -(p1 * q2)) + (p2 * q1 + -(p2 * q1)) + (p1 * q1 + p1 * q1) + (p2 * q2 + p2 * q2) := by
      ac_rfl
    rw [h, Int.add_right_neg, Int.add_right_neg, Int.zero_add, Int.zero_add,
        Int.two_mul, Int.two_mul, ← Int.mul_add]
  have hrhs :
      2 * ((a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4) * (a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4) +
           (a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4) * (a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4)) =
      2 * ((a1 * a1 + b1 * b1) * (a3 * a3 + b3 * b3) + (a2 * a2 + b2 * b2) * (a4 * a4 + b4 * b4)) +
      4 * ((a1 * a3 + b1 * b3) * (a2 * a4 + b2 * b4) + (a1 * b3 - b1 * a3) * (a2 * b4 - b2 * a4)) := by
    have r1 : a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4 = (a1 * a3 + b1 * b3) + (a2 * a4 + b2 * b4) := by ac_rfl
    have r2 : a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4 = (a1 * b3 - b1 * a3) + (a2 * b4 - b2 * a4) := by
      simp only [Int.sub_eq_add_neg]; ac_rfl
    rw [r1, r2, ← hl1, ← hl2]
    generalize a1 * a3 + b1 * b3 = u1
    generalize a2 * a4 + b2 * b4 = u2
    generalize a1 * b3 - b1 * a3 = v1
    generalize a2 * b4 - b2 * a4 = v2
    rw [int_sq_expand u1 u2, int_sq_expand v1 v2]
    have h4 : (4 : Int) * (u1 * u2 + v1 * v2) = 2 * (2 * (u1 * u2) + 2 * (v1 * v2)) := by
      rw [← Int.mul_add, ← Int.mul_assoc]; rfl
    rw [h4, ← Int.mul_add]
    apply congrArg (2 * ·)
    ac_rfl
  rw [hrhs, ← hzn, ← hcross]
  ac_rfl

theorem dirac_s4_hollow_sphere_identity
    (a1 b1 a2 b2 a3 b3 a4 b4 : Int) :
    let e1 := 2 * (a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4)
    let e2 := 2 * (a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4)
    let e3 := 2 * (a1 * a2 + b1 * b2 - a3 * a4 - b3 * b4)
    let e4 := 2 * (a1 * b2 - b1 * a2 - a3 * b4 + b3 * a4)
    let e5 := a1 * a1 + b1 * b1 - a2 * a2 - b2 * b2 - a3 * a3 - b3 * b3 + a4 * a4 + b4 * b4
    let n2 := a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2 + a3 * a3 + b3 * b3 + a4 * a4 + b4 * b4
    e1 * e1 + e2 * e2 + e3 * e3 + e4 * e4 + e5 * e5 = n2 * n2 := by
  dsimp only
  have hb1 := bloch_sphere_identity a1 b1 a2 b2
  have hb2 := bloch_sphere_identity a3 b3 a4 b4
  have hdot := bloch_dot_identity a1 b1 a2 b2 a3 b3 a4 b4
  dsimp only at hb1 hb2 hdot
  have he3 : 2 * (a1 * a2 + b1 * b2 - a3 * a4 - b3 * b4) =
      2 * (a1 * a2 + b1 * b2) - 2 * (a3 * a4 + b3 * b4) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add]; ac_rfl
  have he4 : 2 * (a1 * b2 - b1 * a2 - a3 * b4 + b3 * a4) =
      2 * (a1 * b2 - b1 * a2) - 2 * (a3 * b4 - b3 * a4) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.neg_add, Int.neg_neg]; ac_rfl
  have he5 : a1 * a1 + b1 * b1 - a2 * a2 - b2 * b2 - a3 * a3 - b3 * b3 + a4 * a4 + b4 * b4 =
      ((a1 * a1 + b1 * b1) - (a2 * a2 + b2 * b2)) - ((a3 * a3 + b3 * b3) - (a4 * a4 + b4 * b4)) := by
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]; ac_rfl
  have hn : a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2 + a3 * a3 + b3 * b3 + a4 * a4 + b4 * b4 =
      (a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2) + (a3 * a3 + b3 * b3 + a4 * a4 + b4 * b4) := by ac_rfl
  rw [he3, he4, he5, hn]
  rw [int_sub_sq_expand, int_sub_sq_expand, int_sub_sq_expand, int_sq_expand]
  have he12 :
      2 * (a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4) * (2 * (a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4)) +
      2 * (a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4) * (2 * (a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4)) =
      2 * (2 * ((a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4) * (a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4) +
                (a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4) * (a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4))) := by
    generalize a1 * a3 + b1 * b3 + a2 * a4 + b2 * b4 = R
    generalize a1 * b3 - b1 * a3 + a2 * b4 - b2 * a4 = I
    rw [Int.mul_add, Int.mul_add]
    have t1 : 2 * R * (2 * R) = 2 * (2 * (R * R)) := by ac_rfl
    have t2 : 2 * I * (2 * I) = 2 * (2 * (I * I)) := by ac_rfl
    rw [t1, t2]
  rw [he12, ← hdot]
  generalize 2 * (a1 * a2 + b1 * b2) = x1 at *
  generalize 2 * (a1 * b2 - b1 * a2) = y1 at *
  generalize (a1 * a1 + b1 * b1) - (a2 * a2 + b2 * b2) = z1 at *
  generalize 2 * (a3 * a4 + b3 * b4) = x2 at *
  generalize 2 * (a3 * b4 - b3 * a4) = y2 at *
  generalize (a3 * a3 + b3 * b3) - (a4 * a4 + b4 * b4) = z2 at *
  generalize a1 * a1 + b1 * b1 + a2 * a2 + b2 * b2 = N1 at *
  generalize a3 * a3 + b3 * b3 + a4 * a4 + b4 * b4 = N2 at *
  rw [← hb1, ← hb2]
  simp only [Int.mul_add, Int.sub_eq_add_neg]
  have hcancel :
      2 * (x1 * x2) + 2 * (y1 * y2) + 2 * (z1 * z2) + 2 * (N1 * N2) +
      (x1 * x1 + -(2 * (x1 * x2)) + x2 * x2) +
      (y1 * y1 + -(2 * (y1 * y2)) + y2 * y2) +
      (z1 * z1 + -(2 * (z1 * z2)) + z2 * z2) =
      (2 * (x1 * x2) + -(2 * (x1 * x2))) +
      (2 * (y1 * y2) + -(2 * (y1 * y2))) +
      (2 * (z1 * z2) + -(2 * (z1 * z2))) +
      ((x1 * x1 + y1 * y1 + z1 * z1) + 2 * (N1 * N2) + (x2 * x2 + y2 * y2 + z2 * z2)) := by
    ac_rfl
  rw [hcancel, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg]
  simp only [Int.zero_add]

-- ============================================================================
-- 7. Exact (2m - 1) radial-shell arithmetic bounds (Theorem 4)
--    Covers both Case 1 (0 in W => eps >= 1) and Case 2 (0 not in W => r^2 >= 1 - eps).
-- ============================================================================

theorem radial_shell_case1_upper (m eps : Int) (hm : 1 <= m) (heps : 1 <= eps) :
    m * (1 + eps) - 1 <= (2 * m - 1) * eps := by
  have hm0 : 0 <= m - 1 := Int.sub_nonneg_of_le hm
  have he0 : 0 <= eps - 1 := Int.sub_nonneg_of_le heps
  have h : 0 <= (m - 1) * (eps - 1) := Int.mul_nonneg hm0 he0
  have hdiff : (2 * m - 1) * eps - (m * (1 + eps) - 1) = (m - 1) * (eps - 1) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
               Int.one_mul, Int.mul_one, Int.neg_add, Int.neg_neg]
    have h2 : 2 * m * eps = m * eps + m * eps := by
      rw [Int.two_mul, Int.add_mul]
    rw [h2]
    have hc : m * eps + m * eps + -eps + (-m + -(m * eps) + 1) =
        (m * eps + -(m * eps)) + (m * eps + -eps + (-m + 1)) := by ac_rfl
    rw [hc, Int.add_right_neg, Int.zero_add]
  exact Int.le_of_sub_nonneg (hdiff ▸ h)

theorem radial_shell_case2_upper (m eps r2 : Int) (hm : 1 <= m) (hr : 1 - eps <= r2) :
    (1 + eps) + (m - 1) * ((1 + eps) - r2) - 1 <= (2 * m - 1) * eps := by
  have hm0 : 0 <= m - 1 := Int.sub_nonneg_of_le hm
  have hr0 : 0 <= r2 - (1 - eps) := Int.sub_nonneg_of_le hr
  have h : 0 <= (m - 1) * (r2 - (1 - eps)) := Int.mul_nonneg hm0 hr0
  have hdiff : (2 * m - 1) * eps - ((1 + eps) + (m - 1) * ((1 + eps) - r2) - 1) =
      (m - 1) * (r2 - (1 - eps)) := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg,
               Int.one_mul, Int.mul_one, Int.neg_add, Int.neg_neg]
    have h2 : 2 * m * eps = m * eps + m * eps := by
      rw [Int.two_mul, Int.add_mul]
    rw [h2]
    have hc : m * eps + m * eps + -eps +
        (-1 + -eps + (-m + 1 + (-(m * eps) + eps) + (m * r2 + -r2)) + 1) =
        (m * eps + -(m * eps)) + (1 + -1) + (eps + -eps) +
        (m * r2 + -r2 + (-m + 1 + (m * eps + -eps))) := by ac_rfl
    rw [hc, Int.add_right_neg, Int.add_right_neg, Int.add_right_neg]
    simp only [Int.zero_add]
  exact Int.le_of_sub_nonneg (hdiff ▸ h)

theorem radial_shell_lower_bound (m eps : Int) (hm : 1 <= m) (heps : 0 <= eps) :
    -(2 * m - 1) * eps <= -eps := by
  have h2m : 0 <= 2 * m - 2 := by
    have h1 := Int.mul_le_mul_of_nonneg_left hm (show (0 : Int) <= 2 by decide)
    exact Int.sub_nonneg_of_le (by simpa using h1)
  have h : 0 <= (2 * m - 2) * eps := Int.mul_nonneg h2m heps
  have hdiff : -eps - (-(2 * m - 1) * eps) = (2 * m - 2) * eps := by
    simp only [Int.sub_eq_add_neg, Int.neg_add, Int.add_mul, Int.neg_mul, Int.one_mul, Int.neg_neg]
    have h2e : -(2 * eps) = -eps + -eps := by
      rw [Int.two_mul, Int.neg_add]
    rw [h2e]; ac_rfl
  exact Int.le_of_sub_nonneg (hdiff ▸ h)

theorem radial_shell_sharp_at_eps1 (m : Int) :
    m * (1 + 1) - 1 = (2 * m - 1) * 1 := by
  rw [Int.mul_one, Int.mul_comm m (1 + 1)]
  rfl

-- ============================================================================
-- 8. Exact su(n) Casimir obstruction gap identity (Theorem 4)
--    (n^2 - 1)/n - (n - 1)/n = n - 1, cleared by n: (n^2 - 1) - (n - 1) = n * (n - 1).
-- ============================================================================

theorem su_n_casimir_gap (n : Int) :
    (n * n - 1) - (n - 1) = n * (n - 1) := by
  rw [Int.mul_sub, Int.mul_one]
  simp only [Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  have h : n * n + -1 + (-n + 1) = (1 + -1) + (n * n + -n) := by ac_rfl
  rw [h, Int.add_right_neg, Int.zero_add]

-- ============================================================================
-- 9. Exact Clifford-Weyl central-binomial recurrence and Pochhammer check (Theorem 2)
-- ============================================================================

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

def centralBinom (k : Nat) : Nat := fact (2 * k) / (fact k * fact k)

theorem fact_2k_recurrence (k : Nat) :
    fact (2 * (k + 1)) = 2 * (2 * k + 1) * (k + 1) * fact (2 * k) := by
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h1]
  simp only [fact]
  have h2 : (2 * k + 1) + 1 = 2 * (k + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [h2]
  ac_rfl

theorem clifford_weyl_d2_values :
    (4 ^ 0 = 1 * centralBinom 0) ∧
    (4 ^ 1 = 2 * centralBinom 1) ∧
    (3 * 4 ^ 2 = 8 * centralBinom 2) ∧
    (5 * 4 ^ 3 = 16 * centralBinom 3) ∧
    (35 * 4 ^ 4 = 128 * centralBinom 4) := by
  decide

theorem clifford_weyl_d3_pochhammer_ratio (k : Nat) :
    (2 * k + 1) * fact (2 * k) = fact (2 * k + 1) := by
  rfl

-- ============================================================================
-- 10. Convex-set product lemma and universal quadratic constants (Theorem 3)
--     Sharp constant: 3 + 2*sqrt(2) = (1 + sqrt(2))^2 (from (1 - u)^2 = 4u).
--     Real universal bound: 1 + 8 + 8*(3 + 2*sqrt(2)) = 33 + 16*sqrt(2) < 56 (512 < 529).
--     Complex universal bound: 1 + 16 + 16*(3 + 2*sqrt(2)) = 65 + 32*sqrt(2) < 111 (2048 < 2116).
-- ============================================================================

theorem convex_product_equation (u : Int) :
    (1 - u) * (1 - u) - 4 * u = u * u - 6 * u + 1 := by
  rw [int_sub_sq_expand]
  simp only [Int.one_mul, Int.sub_eq_add_neg]
  have h6 : -(6 * u) = -(2 * u) + -(4 * u) := by
    have : (6 : Int) * u = 2 * u + 4 * u := by rw [← Int.add_mul]; rfl
    rw [this, Int.neg_add]
  rw [h6]
  ac_rfl

theorem universal_quadratic_constants :
    (16 * 16 * 2 < 23 * 23 ∧ 33 + 23 = 56) ∧
    (32 * 32 * 2 < 46 * 46 ∧ 65 + 46 = 111) ∧
    (2 * 2 * 2 < 3 * 3 ∧ 3 + 3 = 6) := by
  decide

end JointNR
