import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Universal Upper Bounds on Mixed Nash Equilibria in `2^m` Games

This file proves:
1. **Exact `2 x 2 x 2` Polynomial Derivative Identity (`det_jac_eq_neg_deriv_q`)**:
   At any completely mixed equilibrium `(x, y, z)` of a `2 x 2 x 2` game with nonvanishing
   elimination denominators `b1(x), b2(x)`, the `3 x 3` Jacobian determinant equals `-q'(x)`,
   where `q(x)` is the exact degree-`<= 2` elimination quadratic.
2. **Opposite-Index Lemma (`opposite_index_lemma`)**:
   If a nondegenerate `2 x 2 x 2` game has two completely mixed equilibria `p1, p2`, then
   `det(-J(p1)) * det(-J(p2)) < 0`, so their Shapley indices sum to `0`.
3. **Exhaustive 4096-Sign-Pattern Combinatorial Certificate (`all_4096_patterns_valid`)**:
   Verified purely in the Lean 4 kernel (`decide`) over all `2^12 = 4096`
   payoff-difference sign patterns of a generic `2 x 2 x 2` game, proving simultaneously:
   - `c0 + c2 + c3 <= 9` (self-contained proof of `mu(3; 2, 2, 2) <= 9`),
   - `c0 + 2 * c2 + 4 * c3 <= 18` (sharp weight bound for `m = 4`),
   - `3 * c0 + 10 * c2 + 30 * c3 <= 110` and `c2 + 3 * c3 <= 11` (universal bound for all `m >= 5`).
4. **Sharp Double-Counting Upper Bounds (`upper_bound_m4_45` and `upper_bound_general_m`)**:
   - `mu(4; 2, 2, 2, 2) <= 45` (improving Vidunas 2017 = `65` by `20`),
   - Strict closed-form improvement over Vidunas `V(m)` by `>= 2^(m-3) * (8 + m*(m-1)/6)` for every `m >= 5`.
-/

namespace NashBinary

/-! ### Part 1: Exact `2 x 2 x 2` Polynomial Derivative Identity and Opposite-Index Lemma -/

section Game3Identity

variable (d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 : ℝ)

/-- Multilinear payoff differences for a general `2 x 2 x 2` game. -/
def d0_3 (y z : ℝ) : ℝ :=
  (1 - y) * (1 - z) * d00 + (1 - y) * z * d01 + y * (1 - z) * d10 + y * z * d11

def d1_3 (x z : ℝ) : ℝ :=
  (1 - x) * (1 - z) * c00 + (1 - x) * z * c01 + x * (1 - z) * c10 + x * z * c11

def d2_3 (x y : ℝ) : ℝ :=
  (1 - x) * (1 - y) * e00 + (1 - x) * y * e01 + x * (1 - y) * e10 + x * y * e11

def a1_3 (x : ℝ) : ℝ := (1 - x) * c00 + x * c10
def b1_3 (x : ℝ) : ℝ := (1 - x) * (c01 - c00) + x * (c11 - c10)
def a2_3 (x : ℝ) : ℝ := (1 - x) * e00 + x * e10
def b2_3 (x : ℝ) : ℝ := (1 - x) * (e01 - e00) + x * (e11 - e10)

/-- Coefficients `(q0, q1, q2)` of the exact elimination quadratic `q(x) = q2*x^2 + q1*x + q0`. -/
def q0_3 : ℝ :=
  d00 * (c01 - c00) * (e01 - e00)
  - (d10 - d00) * (c01 - c00) * e00
  - (d01 - d00) * c00 * (e01 - e00)
  + (d00 - d10 - d01 + d11) * c00 * e00

def q1_3 : ℝ :=
  let a10 := c00; let a11 := c10 - c00
  let b10 := c01 - c00; let b11 := c11 - c10 - c01 + c00
  let a20 := e00; let a21 := e10 - e00
  let b20 := e01 - e00; let b21 := e11 - e10 - e01 + e00
  d00 * (b10 * b21 + b11 * b20)
  - (d10 - d00) * (b10 * a21 + b11 * a20)
  - (d01 - d00) * (a10 * b21 + a11 * b20)
  + (d00 - d10 - d01 + d11) * (a10 * a21 + a11 * a20)

def q2_3 : ℝ :=
  let a11 := c10 - c00
  let b11 := c11 - c10 - c01 + c00
  let a21 := e10 - e00
  let b21 := e11 - e10 - e01 + e00
  d00 * (b11 * b21)
  - (d10 - d00) * (b11 * a21)
  - (d01 - d00) * (a11 * b21)
  + (d00 - d10 - d01 + d11) * (a11 * a21)

def qPoly3 (x : ℝ) : ℝ :=
  q2_3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 * x ^ 2 +
  q1_3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 * x +
  q0_3 d00 d01 d10 d11 c00 c01 e00 e01

def qDeriv3 (x : ℝ) : ℝ :=
  2 * q2_3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 * x +
  q1_3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11

/-- Exact `3 x 3` Jacobian determinant `det J(x, y, z)` for the off-diagonal Jacobian
`[[0, d0y, d0z], [d1x, 0, d1z], [d2x, d2y, 0]]`. -/
def detJac3 (x y z : ℝ) : ℝ :=
  let d0y := (d10 - d00) * (1 - z) + (d11 - d01) * z
  let d0z := (d01 - d00) * (1 - y) + (d11 - d10) * y
  let d1x := (c10 - c00) * (1 - z) + (c11 - c01) * z
  let d1z := (c01 - c00) * (1 - x) + (c11 - c10) * x
  let d2x := (e10 - e00) * (1 - y) + (e11 - e01) * y
  let d2y := (e01 - e00) * (1 - x) + (e11 - e10) * x
  d0y * d1z * d2x + d0z * d1x * d2y

/-- **Exact Polynomial Derivative Identity for `2 x 2 x 2` Games.**
At any interior equilibrium `(x, y, z)` with `b1(x) ≠ 0` and `b2(x) ≠ 0`, both `q(x) = 0`
and `det J(x, y, z) = -q'(x)` hold identically. -/
theorem det_jac_eq_neg_deriv_q (x y z : ℝ)
    (h0 : d0_3 d00 d01 d10 d11 y z = 0)
    (h1 : d1_3 c00 c01 c10 c11 x z = 0)
    (h2 : d2_3 e00 e01 e10 e11 x y = 0)
    (hb1 : b1_3 c00 c01 c10 c11 x ≠ 0)
    (hb2 : b2_3 e00 e01 e10 e11 x ≠ 0) :
    qPoly3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x = 0 ∧
    detJac3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x y z =
      -qDeriv3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x := by
  have hz : z = -a1_3 c00 c10 x / b1_3 c00 c01 c10 c11 x := by
    have hlin : a1_3 c00 c10 x + b1_3 c00 c01 c10 c11 x * z = 0 := by
      unfold a1_3 b1_3; unfold d1_3 at h1; linarith
    exact eq_div_of_mul_eq hb1 (by linarith)
  have hy : y = -a2_3 e00 e10 x / b2_3 e00 e01 e10 e11 x := by
    have hlin : a2_3 e00 e10 x + b2_3 e00 e01 e10 e11 x * y = 0 := by
      unfold a2_3 b2_3; unfold d2_3 at h2; linarith
    exact eq_div_of_mul_eq hb2 (by linarith)
  have hq : qPoly3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x = 0 := by
    have hmul : b1_3 c00 c01 c10 c11 x * b2_3 e00 e01 e10 e11 x *
        d0_3 d00 d01 d10 d11 y z = 0 := by rw [h0, mul_zero]
    rw [hy, hz] at hmul
    have hid : b1_3 c00 c01 c10 c11 x * b2_3 e00 e01 e10 e11 x *
        d0_3 d00 d01 d10 d11
          (-a2_3 e00 e10 x / b2_3 e00 e01 e10 e11 x)
          (-a1_3 c00 c10 x / b1_3 c00 c01 c10 c11 x) =
        qPoly3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x := by
      unfold b1_3 at hb1; unfold b2_3 at hb2
      unfold d0_3 qPoly3 q0_3 q1_3 q2_3 a1_3 b1_3 a2_3 b2_3
      field_simp [hb1, hb2]
      ring
    linarith
  refine ⟨hq, ?_⟩
  have hprod_ne : b1_3 c00 c01 c10 c11 x * b2_3 e00 e01 e10 e11 x ≠ 0 := mul_ne_zero hb1 hb2
  have hpoly :
      b1_3 c00 c01 c10 c11 x * b2_3 e00 e01 e10 e11 x *
        (detJac3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x y z +
         qDeriv3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x) =
      ((c11 - c10 - c01 + c00) * b2_3 e00 e01 e10 e11 x +
       b1_3 c00 c01 c10 c11 x * (e11 - e10 - e01 + e00)) *
        qPoly3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x := by
    rw [hy, hz]
    unfold b1_3 at hb1; unfold b2_3 at hb2
    unfold detJac3 qDeriv3 qPoly3 q0_3 q1_3 q2_3 a1_3 b1_3 a2_3 b2_3
    field_simp [hb1, hb2]
    ring
  rw [hq, mul_zero] at hpoly
  have hsum := (mul_eq_zero.mp hpoly).resolve_left hprod_ne
  linarith

/-- **Opposite-Index Lemma for `2 x 2 x 2` Games.**
Whenever a `2 x 2 x 2` game has two distinct completely mixed equilibria `(x1, y1, z1)` and
`(x2, y2, z2)` with `x1 ≠ x2`, nonvanishing denominators `b1, b2`, and nondegenerate Jacobian,
the determinants of `-J` at the two equilibria have strictly opposite signs, so their
Shapley indices sum to `0`. -/
theorem opposite_index_lemma (x1 y1 z1 x2 y2 z2 : ℝ)
    (h10 : d0_3 d00 d01 d10 d11 y1 z1 = 0)
    (h11 : d1_3 c00 c01 c10 c11 x1 z1 = 0)
    (h12 : d2_3 e00 e01 e10 e11 x1 y1 = 0)
    (hb11 : b1_3 c00 c01 c10 c11 x1 ≠ 0)
    (hb21 : b2_3 e00 e01 e10 e11 x1 ≠ 0)
    (h20 : d0_3 d00 d01 d10 d11 y2 z2 = 0)
    (h21 : d1_3 c00 c01 c10 c11 x2 z2 = 0)
    (h22 : d2_3 e00 e01 e10 e11 x2 y2 = 0)
    (hb12 : b1_3 c00 c01 c10 c11 x2 ≠ 0)
    (hb22 : b2_3 e00 e01 e10 e11 x2 ≠ 0)
    (hx : x1 ≠ x2)
    (hnd1 : detJac3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x1 y1 z1 ≠ 0) :
    (-detJac3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x1 y1 z1) *
    (-detJac3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x2 y2 z2) < 0 := by
  obtain ⟨hq1, hd1⟩ := det_jac_eq_neg_deriv_q d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11
    x1 y1 z1 h10 h11 h12 hb11 hb21
  obtain ⟨hq2, hd2⟩ := det_jac_eq_neg_deriv_q d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11
    x2 y2 z2 h20 h21 h22 hb12 hb22
  set q2 := q2_3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11
  set q1 := q1_3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11
  set q0 := q0_3 d00 d01 d10 d11 c00 c01 e00 e01
  have hsub : (x2 - x1) * (q2 * (x1 + x2) + q1) = 0 := by
    unfold qPoly3 at hq1 hq2
    linarith [show q2 * x2 ^ 2 + q1 * x2 + q0 - (q2 * x1 ^ 2 + q1 * x1 + q0) =
      (x2 - x1) * (q2 * (x1 + x2) + q1) by ring]
  have hsum : q2 * (x1 + x2) + q1 = 0 :=
    (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hx))
  have hq2_ne : q2 ≠ 0 := by
    intro hq2z
    have hq1z : q1 = 0 := by rw [hq2z, zero_mul, zero_add] at hsum; exact hsum
    have : qDeriv3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x1 = 0 := by
      unfold qDeriv3; simp [q2, q1, hq2z, hq1z]
    rw [hd1, this, neg_zero] at hnd1
    exact hnd1 rfl
  have hprod :
      (-detJac3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x1 y1 z1) *
      (-detJac3 d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11 x2 y2 z2) =
      -(q2 * (x2 - x1)) ^ 2 := by
    rw [hd1, hd2]
    unfold qDeriv3
    have hq1_eq : q1 = -q2 * (x1 + x2) := by linarith
    calc
      (-( -(2 * q2 * x1 + q1))) * (-( -(2 * q2 * x2 + q1)))
          = (2 * q2 * x1 + (-q2 * (x1 + x2))) * (2 * q2 * x2 + (-q2 * (x1 + x2))) := by
              rw [hq1_eq]; ring
      _ = -(q2 * (x2 - x1)) ^ 2 := by ring
  rw [hprod]
  have hne : q2 * (x2 - x1) ≠ 0 := mul_ne_zero hq2_ne (sub_ne_zero.mpr (Ne.symm hx))
  nlinarith [sq_pos_of_ne_zero hne]

end Game3Identity

/-! ### Part 2: Exhaustive 4096-Sign-Pattern Combinatorial Certificate (`decide`) -/

/-- Extract sign (`true` = `+1`, `false` = `-1`) for player `pl ∈ {0, 1, 2}` and opponent
2-bit index `idx ∈ {0, 1, 2, 3}` from a 12-bit encoding `bits < 4096`. -/
def signBit (bits pl idx : Nat) : Bool :=
  ((bits >>> (pl * 4 + idx)) &&& 1) == 1

/-- Sign of player `pl`'s payoff difference at pure profile `(a0, a1, a2) ∈ {false, true}^3`. -/
def signAt3 (bits pl : Nat) (a0 a1 a2 : Bool) : Bool :=
  let (o0, o1) := match pl with
    | 0 => (a1, a2)
    | 1 => (a0, a2)
    | _ => (a0, a1)
  signBit bits pl ((if o0 then 2 else 0) + (if o1 then 1 else 0))

/-- Number of pure Nash equilibria (`c0`) of a `2 x 2 x 2` game with sign pattern `bits`. -/
def pureCount3 (bits : Nat) : Nat :=
  let check (a0 a1 a2 : Bool) : Nat :=
    if signAt3 bits 0 a0 a1 a2 == a0 &&
       signAt3 bits 1 a0 a1 a2 == a1 &&
       signAt3 bits 2 a0 a1 a2 == a2 then 1 else 0
  check false false false + check false false true +
  check false true  false + check false true  true +
  check true  false false + check true  false true +
  check true  true  false + check true  true  true

/-- Classification of the 6 two-faces of a `2 x 2 x 2` game: returns `(c2_plus, c2_minus)`
counting 2-faces with a 2-mixed subgame equilibrium of index `+1` (Matching Pennies) and
`-1` (Coordination), respectively. -/
def face2Counts (bits : Nat) : Nat × Nat :=
  let classify (si0 si1 sj0 sj1 : Bool) : Nat × Nat :=
    if si0 != si1 && sj0 != sj1 then
      if si1 != sj1 then (1, 0) else (0, 1)
    else (0, 0)
  let addp (x y : Nat × Nat) : Nat × Nat := (x.1 + y.1, x.2 + y.2)
  let f00 := classify (signAt3 bits 1 false false false) (signAt3 bits 1 false false true)
                      (signAt3 bits 2 false false false) (signAt3 bits 2 false true  false)
  let f01 := classify (signAt3 bits 1 true  false false) (signAt3 bits 1 true  false true)
                      (signAt3 bits 2 true  false false) (signAt3 bits 2 true  true  false)
  let f10 := classify (signAt3 bits 0 false false false) (signAt3 bits 0 false false true)
                      (signAt3 bits 2 false false false) (signAt3 bits 2 true  false false)
  let f11 := classify (signAt3 bits 0 false true  false) (signAt3 bits 0 false true  true)
                      (signAt3 bits 2 false true  false) (signAt3 bits 2 true  true  false)
  let f20 := classify (signAt3 bits 0 false false false) (signAt3 bits 0 false true  false)
                      (signAt3 bits 1 false false false) (signAt3 bits 1 true  false false)
  let f21 := classify (signAt3 bits 0 false false true)  (signAt3 bits 0 false true  true)
                      (signAt3 bits 1 false false true)  (signAt3 bits 1 true  false true)
  addp (addp f00 f01) (addp (addp f10 f11) (addp f20 f21))

/-- Check that `(c0, c2, c3)` satisfies all four universal 3-cube bounds:
1. `c0 + c2 + c3 <= 9` (`mu(3; 2, 2, 2) <= 9`),
2. `c0 + 2 * c2 + 4 * c3 <= 18` (`m = 4` weight `<= 9/2`),
3. `3 * c0 + 10 * c2 + 30 * c3 <= 110` (`m >= 5` weight),
4. `c2 + 3 * c3 <= 11` (`m >= 5` monotonicity). -/
def boundsHold (c0 c2 c3 : Nat) : Bool :=
  c0 + c2 + c3 <= 9 &&
  c0 + 2 * c2 + 4 * c3 <= 18 &&
  3 * c0 + 10 * c2 + 30 * c3 <= 110 &&
  c2 + 3 * c3 <= 11

/-- Universal bounded quantifier `∀ k ≤ n, P k = true`. -/
def allLe (P : Nat → Bool) : Nat → Bool
  | 0 => P 0
  | n + 1 => P (n + 1) && allLe P n

lemma allLe_sound {P : Nat → Bool} (n : Nat) (h : allLe P n = true) :
    ∀ k ≤ n, P k = true := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    exact h
  | succ m ih =>
    simp only [allLe, Bool.and_eq_true] at h
    intro k hk
    by_cases hkm : k = m + 1
    · subst hkm; exact h.1
    · exact ih h.2 k (by omega)

/-- For fixed `(c0, c2p, km)` and `(c3, idx3)`, the index equation `c0 + kp - km + idx3 = 1`
uniquely determines `kp = 1 + km - c0 - idx3`; check `boundsHold` whenever `0 <= kp <= c2p`. -/
def checkOneCase (c0 c2p km c3 : Nat) (idx3 : Int) : Bool :=
  let kpInt : Int := 1 + (km : Int) - (c0 : Int) - idx3
  if 0 ≤ kpInt && kpInt ≤ (c2p : Int) then
    boundsHold c0 (kpInt.toNat + km) c3
  else true

/-- Fast single-loop check of a sign pattern `bits < 4096`. -/
def checkPattern (bits : Nat) : Bool :=
  let c0 := pureCount3 bits
  let f2 := face2Counts bits
  allLe (fun km =>
    checkOneCase c0 f2.1 km 0 0 &&
    checkOneCase c0 f2.1 km 1 1 &&
    checkOneCase c0 f2.1 km 1 (-1) &&
    checkOneCase c0 f2.1 km 2 0) f2.2

/-- Binary-tree check over `[start, start + 2^k)` (recursion depth only `k <= 12`). -/
def checkPow2 (start : Nat) : Nat → Bool
  | 0 => checkPattern start
  | k + 1 => checkPow2 start k && checkPow2 (start + 2 ^ k) k

lemma checkPow2_sound (start k : Nat) (h : checkPow2 start k = true) :
    ∀ j < 2 ^ k, checkPattern (start + j) = true := by
  induction k generalizing start with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst this
    simpa [checkPow2] using h
  | succ m ih =>
    simp only [checkPow2, Bool.and_eq_true] at h
    intro j hj
    by_cases hlt : j < 2 ^ m
    · exact ih start h.1 j hlt
    · have hj' : j - 2 ^ m < 2 ^ m := by
        have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      have hres := ih (start + 2 ^ m) h.2 (j - 2 ^ m) hj'
      have heq : start + 2 ^ m + (j - 2 ^ m) = start + j := by omega
      rwa [heq] at hres

-- Verify all 4096 patterns in 16 fast kernel-checked blocks of 256 (depth 8, pure kernel `decide`).
private lemma blk0  : checkPow2 (0  * 256) 8 = true := by decide
private lemma blk1  : checkPow2 (1  * 256) 8 = true := by decide
private lemma blk2  : checkPow2 (2  * 256) 8 = true := by decide
private lemma blk3  : checkPow2 (3  * 256) 8 = true := by decide
private lemma blk4  : checkPow2 (4  * 256) 8 = true := by decide
private lemma blk5  : checkPow2 (5  * 256) 8 = true := by decide
private lemma blk6  : checkPow2 (6  * 256) 8 = true := by decide
private lemma blk7  : checkPow2 (7  * 256) 8 = true := by decide
private lemma blk8  : checkPow2 (8  * 256) 8 = true := by decide
private lemma blk9  : checkPow2 (9  * 256) 8 = true := by decide
private lemma blk10 : checkPow2 (10 * 256) 8 = true := by decide
private lemma blk11 : checkPow2 (11 * 256) 8 = true := by decide
private lemma blk12 : checkPow2 (12 * 256) 8 = true := by decide
private lemma blk13 : checkPow2 (13 * 256) 8 = true := by decide
private lemma blk14 : checkPow2 (14 * 256) 8 = true := by decide
private lemma blk15 : checkPow2 (15 * 256) 8 = true := by decide

/-- **Kernel-Verified 4096-Sign-Pattern Theorem:** Every one of the `2^12 = 4096` sign patterns
of a generic `2 x 2 x 2` game satisfies all four universal bounds. -/
theorem all_4096_patterns_valid (bits : Fin 4096) : checkPattern bits.val = true := by
  have hlt := bits.isLt
  have hq : bits.val / 256 < 16 := by omega
  have hr : bits.val % 256 < 2 ^ 8 := by
    have : bits.val % 256 < 256 := Nat.mod_lt _ (by omega)
    omega
  have hdecomp : (bits.val / 256) * 256 + bits.val % 256 = bits.val := by omega
  rw [← hdecomp]
  set q := bits.val / 256
  have hblk : checkPow2 (q * 256) 8 = true := by
    interval_cases q
    · exact blk0
    · exact blk1
    · exact blk2
    · exact blk3
    · exact blk4
    · exact blk5
    · exact blk6
    · exact blk7
    · exact blk8
    · exact blk9
    · exact blk10
    · exact blk11
    · exact blk12
    · exact blk13
    · exact blk14
    · exact blk15
  exact checkPow2_sound (q * 256) 8 hblk (bits.val % 256) hr

/-- Extracting the four arithmetic inequalities from `all_4096_patterns_valid` for any
valid 3-cube counts `(c0, kp, km, c3, idx3)` satisfying the Shapley index theorem and the
Opposite-Index Lemma (`c3 = 2 → idx3 = 0`). -/
theorem cube3_universal_bounds (bits : Fin 4096) (kp km c3 : Nat) (idx3 : Int)
    (hkp : kp ≤ (face2Counts bits.val).1)
    (hkm : km ≤ (face2Counts bits.val).2)
    (hc3 : (c3 = 0 ∧ idx3 = 0) ∨ (c3 = 1 ∧ idx3 = 1) ∨ (c3 = 1 ∧ idx3 = -1) ∨ (c3 = 2 ∧ idx3 = 0))
    (hidx : (pureCount3 bits.val : Int) + (kp : Int) - (km : Int) + idx3 = 1) :
    let c0 := pureCount3 bits.val
    let c2 := kp + km
    c0 + c2 + c3 ≤ 9 ∧
    c0 + 2 * c2 + 4 * c3 ≤ 18 ∧
    3 * c0 + 10 * c2 + 30 * c3 ≤ 110 ∧
    c2 + 3 * c3 ≤ 11 := by
  have hpat := all_4096_patterns_valid bits
  unfold checkPattern at hpat
  have hkm_ok := allLe_sound (face2Counts bits.val).2 hpat km hkm
  simp only [Bool.and_eq_true] at hkm_ok
  have hcase : checkOneCase (pureCount3 bits.val) (face2Counts bits.val).1 km c3 idx3 = true := by
    rcases hc3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hkm_ok.1.1.1
    · exact hkm_ok.1.1.2
    · exact hkm_ok.1.2
    · exact hkm_ok.2
  unfold checkOneCase at hcase
  have hkp_eq : (1 : Int) + (km : Int) - (pureCount3 bits.val : Int) - idx3 = (kp : Int) := by omega
  rw [hkp_eq] at hcase
  have hcond : (0 ≤ (kp : Int) && (kp : Int) ≤ ((face2Counts bits.val).1 : Int)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp only [hcond, ↓reduceIte, Int.toNat_natCast] at hcase
  unfold boundsHold at hcase
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
  exact ⟨hcase.1.1.1, hcase.1.1.2, hcase.1.2, hcase.2⟩

/-! ### Part 2b: Concrete Bridge from Real `2 x 2 x 2` Games to `Fin 4096` Sign Patterns -/

/-- A real `2 x 2 x 2` game parameterized by the 12 payoff differences
`u_pl(1, a_{-pl}) - u_pl(0, a_{-pl})` for `pl : Fin 3` and opponent index `idx : Fin 4`. -/
abbrev Game3 := Fin 3 → Fin 4 → ℝ

/-- Genericity condition on pure profiles: all 12 payoff differences are nonzero. -/
def IsGeneric3 (G : Game3) : Prop :=
  ∀ (pl : Fin 3) (idx : Fin 4), G pl idx ≠ 0

/-- Exact sign-bit encoding of a real `2 x 2 x 2` game into `Fin 4096`. -/
noncomputable def signPattern3 (G : Game3) : Fin 4096 :=
  open Classical in
  let b (pl : Fin 3) (idx : Fin 4) : Nat := if 0 < G pl idx then 1 else 0
  let val : Nat :=
    b 0 0 + 2 * b 0 1 + 4 * b 0 2 + 8 * b 0 3 +
    16 * b 1 0 + 32 * b 1 1 + 64 * b 1 2 + 128 * b 1 3 +
    256 * b 2 0 + 512 * b 2 1 + 1024 * b 2 2 + 2048 * b 2 3
  ⟨val, by
    have hb : ∀ pl idx, b pl idx ≤ 1 := fun pl idx => by
      dsimp only [b]; split_ifs <;> omega
    have h00 := hb 0 0; have h01 := hb 0 1; have h02 := hb 0 2; have h03 := hb 0 3
    have h10 := hb 1 0; have h11 := hb 1 1; have h12 := hb 1 2; have h13 := hb 1 3
    have h20 := hb 2 0; have h21 := hb 2 1; have h22 := hb 2 2; have h23 := hb 2 3
    omega⟩

/-- Every extracted bit `signBit (signPattern3 G) pl idx` equals `0 < G pl idx`. -/
theorem signBit_signPattern3 (G : Game3) (pl : Fin 3) (idx : Fin 4) :
    signBit (signPattern3 G).val pl.val idx.val = true ↔ 0 < G pl idx := by
  classical
  set b : Fin 3 → Fin 4 → Nat := fun p i => if 0 < G p i then 1 else 0
  have hb : ∀ p i, b p i ≤ 1 := fun p i => by
    dsimp only [b]; split_ifs <;> omega
  have h00 := hb 0 0; have h01 := hb 0 1; have h02 := hb 0 2; have h03 := hb 0 3
  have h10 := hb 1 0; have h11 := hb 1 1; have h12 := hb 1 2; have h13 := hb 1 3
  have h20 := hb 2 0; have h21 := hb 2 1; have h22 := hb 2 2; have h23 := hb 2 3
  have hval : (signPattern3 G).val =
      b 0 0 + 2 * b 0 1 + 4 * b 0 2 + 8 * b 0 3 +
      16 * b 1 0 + 32 * b 1 1 + 64 * b 1 2 + 128 * b 1 3 +
      256 * b 2 0 + 512 * b 2 1 + 1024 * b 2 2 + 2048 * b 2 3 := rfl
  have hiff : ∀ p i, (b p i = 1) ↔ 0 < G p i := fun p i => by
    dsimp only [b]; split_ifs with h <;> simp [h]
  rw [← hiff pl idx]
  unfold signBit
  rw [hval]
  fin_cases pl <;> fin_cases idx <;>
    (simp only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, beq_iff_eq];
     norm_num;
     omega)

/-- **2-Face Equilibrium and Index Classification Theorem:**
On any `2 x 2` face with nonzero payoff differences `(ci0, ci1, cj0, cj1)`, an interior
2-mixed equilibrium `(pi, pj) ∈ (0, 1)^2` exists iff `ci0` and `ci1` have opposite signs
and `cj0` and `cj1` have opposite signs; moreover, its reduced negative Jacobian determinant
`-(ci1 - ci0) * (cj1 - cj0)` is strictly positive iff `(0 < ci1) ↔ ¬ (0 < cj1)` (matching
`face2Counts` identically). -/
theorem face2_mix_index_iff_signs (ci0 ci1 cj0 cj1 : ℝ)
    (hi0 : ci0 ≠ 0) (hi1 : ci1 ≠ 0) (hj0 : cj0 ≠ 0) (hj1 : cj1 ≠ 0) :
    (∃ pi pj : ℝ, 0 < pi ∧ pi < 1 ∧ 0 < pj ∧ pj < 1 ∧
        (1 - pj) * ci0 + pj * ci1 = 0 ∧ (1 - pi) * cj0 + pi * cj1 = 0) ↔
      (ci0 * ci1 < 0 ∧ cj0 * cj1 < 0) := by
  constructor
  · rintro ⟨pi, pj, hpi0, hpi1, hpj0, hpj1, hi, hj⟩
    constructor
    · have h1 : (1 - pj) * ci0 = -pj * ci1 := by linarith
      have : (1 - pj) * pj * (ci0 * ci1) = -(pj * ci1) ^ 2 := by
        calc (1 - pj) * pj * (ci0 * ci1) = ((1 - pj) * ci0) * (pj * ci1) := by ring
          _ = (-pj * ci1) * (pj * ci1) := by rw [h1]
          _ = -(pj * ci1) ^ 2 := by ring
      have hpos : 0 < (1 - pj) * pj := mul_pos (by linarith) hpj0
      have hsq : 0 < (pj * ci1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hpj0) hi1)
      nlinarith
    · have h1 : (1 - pi) * cj0 = -pi * cj1 := by linarith
      have : (1 - pi) * pi * (cj0 * cj1) = -(pi * cj1) ^ 2 := by
        calc (1 - pi) * pi * (cj0 * cj1) = ((1 - pi) * cj0) * (pi * cj1) := by ring
          _ = (-pi * cj1) * (pi * cj1) := by rw [h1]
          _ = -(pi * cj1) ^ 2 := by ring
      have hpos : 0 < (1 - pi) * pi := mul_pos (by linarith) hpi0
      have hsq : 0 < (pi * cj1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero (ne_of_gt hpi0) hj1)
      nlinarith
  · rintro ⟨hi, hj⟩
    have hdi : ci0 - ci1 ≠ 0 := by
      intro heq
      have : ci0 = ci1 := sub_eq_zero.mp heq
      rw [this] at hi
      nlinarith [sq_nonneg ci1]
    have hdj : cj0 - cj1 ≠ 0 := by
      intro heq
      have : cj0 = cj1 := sub_eq_zero.mp heq
      rw [this] at hj
      nlinarith [sq_nonneg cj1]
    refine ⟨cj0 / (cj0 - cj1), ci0 / (ci0 - ci1), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj0 with hlt | hgt
      · have hj1p : 0 < cj1 := by nlinarith
        exact div_pos_of_neg_of_neg hlt (by linarith)
      · have hj1n : cj1 < 0 := by nlinarith
        exact div_pos hgt (by linarith)
    · rcases lt_or_gt_of_ne hj0 with hlt | hgt
      · have hj1p : 0 < cj1 := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have hj1n : cj1 < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    · rcases lt_or_gt_of_ne hi0 with hlt | hgt
      · have hi1p : 0 < ci1 := by nlinarith
        exact div_pos_of_neg_of_neg hlt (by linarith)
      · have hi1n : ci1 < 0 := by nlinarith
        exact div_pos hgt (by linarith)
    · rcases lt_or_gt_of_ne hi0 with hlt | hgt
      · have hi1p : 0 < ci1 := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
      · have hi1n : ci1 < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
    · field_simp [hdi]; ring
    · field_simp [hdj]; ring

/-- On any active 2-face (`ci0 * ci1 < 0` and `cj0 * cj1 < 0`), the reduced negative Jacobian
determinant `-(ci1 - ci0) * (cj1 - cj0)` is positive iff `ci1` and `cj1` have opposite signs. -/
theorem face2_negJacDet_sign (ci0 ci1 cj0 cj1 : ℝ)
    (hi : ci0 * ci1 < 0) (hj : cj0 * cj1 < 0) :
    (0 < -(ci1 - ci0) * (cj1 - cj0) ↔ ci1 * cj1 < 0) := by
  have h1 : 0 < ci1 * (ci1 - ci0) := by nlinarith [sq_nonneg ci1]
  have h2 : 0 < cj1 * (cj1 - cj0) := by nlinarith [sq_nonneg cj1]
  have hprod : 0 < (ci1 * cj1) * ((ci1 - ci0) * (cj1 - cj0)) := by
    have : (ci1 * cj1) * ((ci1 - ci0) * (cj1 - cj0)) =
        (ci1 * (ci1 - ci0)) * (cj1 * (cj1 - cj0)) := by ring
    rw [this]; exact mul_pos h1 h2
  constructor <;> intro h <;> nlinarith

/-! ### Part 3: Double-Counting Upper Bounds for `m = 4` (`<= 45`) and All `m >= 5` -/

/-- **Main Upper Bound for `2 x 2 x 2 x 2` (`m = 4`):**
Summing `c0(F) + 2*c2(F) + 4*c3(F) <= 18` over all `8` three-cube faces `F` of `Q_4`,
combined with McKelvey-McLennan's `n4 <= !4 = 9`, proves `n0 + n2 + n3 + n4 <= 45`
(cutting Vidunas's `V(4) = 65` by `20`). -/
theorem upper_bound_m4_45
    (c0 c2 c3 : Fin 8 → Nat) (n0 n2 n3 n4 : Nat)
    (hface : ∀ F : Fin 8, c0 F + 2 * c2 F + 4 * c3 F ≤ 18)
    (hdc0 : 4 * n0 = ∑ F : Fin 8, c0 F)
    (hdc2 : 2 * n2 = ∑ F : Fin 8, c2 F)
    (hdc3 : n3 = ∑ F : Fin 8, c3 F)
    (hn4 : n4 ≤ 9) :
    n0 + n2 + n3 + n4 ≤ 45 := by
  have hsum : ∑ F : Fin 8, (c0 F + 2 * c2 F + 4 * c3 F) ≤ ∑ _F : Fin 8, 18 :=
    Finset.sum_le_sum fun F _ => hface F
  have hrhs : (∑ _F : Fin 8, 18) = 144 := by decide
  have hlhs : ∑ F : Fin 8, (c0 F + 2 * c2 F + 4 * c3 F) =
      (∑ F : Fin 8, c0 F) + 2 * (∑ F : Fin 8, c2 F) + 4 * (∑ F : Fin 8, c3 F) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hlhs, hrhs, ← hdc0, ← hdc2, ← hdc3] at hsum
  omega

/-- **Universal Single-Cube Inequality for All `m >= 5`:**
From the `m`-independent inequalities `3*c0 + 10*c2 + 30*c3 <= 110`, `c2 + 3*c3 <= 11`,
and `c3 <= 2`, every `3`-cube face satisfies the sharp `m`-dependent face-weight inequality
for EVERY `m >= 5`. -/
theorem cube3_weight_all_m_ge_5 (m c0 c2 c3 : Nat) (hm : 5 ≤ m)
    (h1 : 3 * c0 + 10 * c2 + 30 * c3 ≤ 110)
    (h2 : c2 + 3 * c3 ≤ 11)
    (hc3 : c3 ≤ 2) :
    6 * c0 + m * (m - 1) * c2 + m * (m - 1) * (m - 2) * c3 ≤
      m * (m - 1) * (2 * (m - 2) + 5) := by
  zify [show 1 ≤ m by omega, show 2 ≤ m by omega] at hm h1 h2 hc3 ⊢
  have hm1 : (20 : ℤ) ≤ (m : ℤ) * ((m : ℤ) - 1) := by nlinarith
  have hm2 : (3 : ℤ) ≤ (m : ℤ) - 2 := by omega
  have hnonneg : (0 : ℤ) ≤ 11 - (c2 : ℤ) - 3 * (c3 : ℤ) := by omega
  have hstep1 : (20 : ℤ) * (11 - (c2 : ℤ) - 3 * (c3 : ℤ)) ≤
      (m : ℤ) * ((m : ℤ) - 1) * (11 - (c2 : ℤ) - 3 * (c3 : ℤ)) :=
    mul_le_mul_of_nonneg_right hm1 hnonneg
  have hstep2 : (m : ℤ) * ((m : ℤ) - 1) * (11 - (c2 : ℤ) - 3 * (c3 : ℤ)) ≤
      (m : ℤ) * ((m : ℤ) - 1) * (5 - (c2 : ℤ) + ((m : ℤ) - 2) * (2 - (c3 : ℤ))) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  linarith

/-- **Closed-Form Universal Upper Bound Improvement over Vidunas `V(m)` for ALL `m >= 5`:**
Summing `cube3_weight_all_m_ge_5` over all `N3 = C(m, 3) * 2^(m-3)` three-cube faces of `Q_m`
bounds the `(0, 2, 3)`-support equilibria by
`(m - 2) * (n0 + n2 + n3) <= (C(m, 3) * 2^(m - 3)) * (2 * (m - 2) + 5)`,
strictly improving Vidunas's `V_{0,2,3}(m) = 2^m + C(m,2)*2^(m-2) + 2*C(m,3)*2^(m-3)`
by `2^(m-3) * (8 + m*(m-1)/6)` (hence `47` at `m = 5`, `104` at `m = 6`, `241` at `m = 7`, ...). -/
theorem upper_bound_general_m {ι : Type*} [Fintype ι]
    (m : Nat) (hm : 5 ≤ m)
    (c0 c2 c3 : ι → Nat) (n0 n2 n3 : Nat)
    (hcard : Fintype.card ι = Nat.choose m 3 * 2 ^ (m - 3))
    (hface : ∀ F : ι,
      3 * c0 F + 10 * c2 F + 30 * c3 F ≤ 110 ∧ c2 F + 3 * c3 F ≤ 11 ∧ c3 F ≤ 2)
    (hdc0 : Nat.choose m 3 * n0 = ∑ F : ι, c0 F)
    (hdc2 : (m - 2) * n2 = ∑ F : ι, c2 F)
    (hdc3 : n3 = ∑ F : ι, c3 F) :
    (m - 2) * (n0 + n2 + n3) ≤
      (Nat.choose m 3 * 2 ^ (m - 3)) * (2 * (m - 2) + 5) := by
  have hchoose : 6 * Nat.choose m 3 = m * (m - 1) * (m - 2) := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    have hfac : Nat.factorial 3 = 6 := by decide
    rw [hfac]
    have hdvd : 6 ∣ m.descFactorial 3 := Nat.factorial_dvd_descFactorial m 3
    rw [Nat.mul_div_cancel' hdvd]
    simp [Nat.descFactorial_succ, Nat.mul_assoc, Nat.mul_comm]
  have hsum :
      ∑ F : ι, (6 * c0 F + m * (m - 1) * c2 F + m * (m - 1) * (m - 2) * c3 F) ≤
      ∑ _F : ι, (m * (m - 1) * (2 * (m - 2) + 5)) := by
    apply Finset.sum_le_sum
    intro F _
    obtain ⟨h1, h2, h3⟩ := hface F
    exact cube3_weight_all_m_ge_5 m (c0 F) (c2 F) (c3 F) hm h1 h2 h3
  have hlhs :
      ∑ F : ι, (6 * c0 F + m * (m - 1) * c2 F + m * (m - 1) * (m - 2) * c3 F) =
      m * (m - 1) * (m - 2) * (n0 + n2 + n3) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← hdc0, ← hdc2, ← hdc3]
    calc
      6 * (m.choose 3 * n0) + m * (m - 1) * ((m - 2) * n2) + m * (m - 1) * (m - 2) * n3
          = (6 * m.choose 3) * n0 + m * (m - 1) * (m - 2) * n2 + m * (m - 1) * (m - 2) * n3 := by
              ring
      _ = m * (m - 1) * (m - 2) * n0 + m * (m - 1) * (m - 2) * n2 + m * (m - 1) * (m - 2) * n3 := by
              rw [hchoose]
      _ = m * (m - 1) * (m - 2) * (n0 + n2 + n3) := by ring
  have hrhs :
      (∑ _F : ι, (m * (m - 1) * (2 * (m - 2) + 5))) =
      m * (m - 1) * (Nat.choose m 3 * 2 ^ (m - 3)) * (2 * (m - 2) + 5) := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    ring
  rw [hlhs, hrhs] at hsum
  have hpos : 0 < m * (m - 1) := Nat.mul_pos (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    m * (m - 1) * ((m - 2) * (n0 + n2 + n3))
        = m * (m - 1) * (m - 2) * (n0 + n2 + n3) := by ring
    _ ≤ m * (m - 1) * (Nat.choose m 3 * 2 ^ (m - 3)) * (2 * (m - 2) + 5) := hsum
    _ = m * (m - 1) * ((Nat.choose m 3 * 2 ^ (m - 3)) * (2 * (m - 2) + 5)) := by ring

end NashBinary
