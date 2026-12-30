import Gaps.Stacks

/-!
# Theorem 1: the algebra of one gap

`SH = Σ_{g ≥ 1} H_g` and `SH2 = Σ_{g ≥ 1} H_g²`, where `H_g = x^g (P + Q g)`, are written
with the closed geometric sums used in `proof1gap.py`. `Gaps/Sums.lean` proves that these
closed forms really are the sums.
-/

namespace Gaps

section Field
variable {K : Type*} [Field K]

/-- `Σ_{n ≥ 1} rⁿ`, `Σ_{n ≥ 1} n rⁿ`, `Σ_{n ≥ 1} n² rⁿ`. -/
def g0 (r : K) : K := r / (1 - r)
def g1 (r : K) : K := r / (1 - r) ^ 2
def g2 (r : K) : K := r * (1 + r) / (1 - r) ^ 3

def P (x : K) : K := x * ((1 + U x) * g1 x + T x * g2 x)
def Q (x : K) : K := x * T x * g1 x

def SH (x : K) : K := P x * g0 x + Q x * g1 x
def SH2 (x : K) : K :=
  P x ^ 2 * g0 (x ^ 2) + 2 * P x * Q x * g1 (x ^ 2) + Q x ^ 2 * g2 (x ^ 2)

/-- `Σ_{a, b ≥ 1} x^(a+b)` and `Σ_{a, b ≥ 1} (a + b) x^(a+b)`. -/
def W1 (x : K) : K := x ^ 2 / (1 - x) ^ 2
def W2 (x : K) : K := 2 * x ^ 2 / (1 - x) ^ 3

/-- The closed form stated in Theorem 1. -/
def L1 (x : K) : K :=
  x ^ 5 * (2 + 3 * x ^ 3 - 4 * x ^ 4 + x ^ 5 + 2 * x ^ 6 - 7 * x ^ 7 + 4 * x ^ 8 + x ^ 9)
    / ((1 - x ^ 2) ^ 3 * D x ^ 2)

theorem P_closed {x : K} (hx : 1 - x ≠ 0) (hD : D x ≠ 0) :
    P x = x ^ 2 * (1 - x + x ^ 2) / D x := by
  unfold P T U g1 g2
  field_simp
  unfold D
  ring

theorem Q_closed {x : K} (hx : 1 - x ≠ 0) : Q x = x ^ 3 * (1 - x) / D x := by
  unfold Q T g1
  field_simp

theorem SH_closed {x : K} (hx : 1 - x ≠ 0) (hD : D x ≠ 0) :
    SH x = x ^ 3 * (1 + x ^ 2) / ((1 - x) * D x) := by
  unfold SH
  rw [P_closed hx hD, Q_closed hx]
  unfold g0 g1
  field_simp
  ring

theorem SH2_closed {x : K} (hx : 1 - x ≠ 0) (hx' : 1 + x ≠ 0) (hD : D x ≠ 0) :
    SH2 x = x ^ 6 * (1 + 2 * x + x ^ 2 + 2 * x ^ 3 + 3 * x ^ 4 + x ^ 6)
      / ((1 - x) * (1 + x) ^ 3 * D x ^ 2) := by
  have h2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  unfold SH2
  rw [P_closed hx hD, Q_closed hx]
  unfold g0 g1 g2
  rw [h2]
  field_simp
  ring

/-- **Theorem 1, algebra.** Step 5 of the proof gives the stated closed form. -/
theorem theorem1_algebra {x : K} (hx : 1 - x ≠ 0) (hx' : 1 + x ≠ 0) (hD : D x ≠ 0) :
    2 * T x * W2 x * SH x
      + W1 x * (2 * (2 * U x - 2 * T x) * SH x - 3 * SH2 x + 2 * SH x) = L1 x := by
  have h2 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [SH_closed hx hD, SH2_closed hx hx' hD]
  unfold L1 T U W1 W2
  rw [h2]
  field_simp
  unfold D
  ring

/-- The part of `L1` in which both stacks bridge the gap. -/
theorem hole_part {x : K} (hx : 1 - x ≠ 0) (hx' : 1 + x ≠ 0) (hD : D x ≠ 0) :
    W1 x * SH2 x = x ^ 8 * (1 + 2 * x + x ^ 2 + 2 * x ^ 3 + 3 * x ^ 4 + x ^ 6)
      / ((1 - x) ^ 3 * (1 + x) ^ 3 * D x ^ 2) := by
  rw [SH2_closed hx hx' hD]
  unfold W1
  field_simp

/-- The rest of `L1` has no factor `1 + x` in its denominator, but it does have `(1 - x)³`. -/
theorem no_hole_part {x : K} (hx : 1 - x ≠ 0) (hD : D x ≠ 0) :
    2 * T x * W2 x * SH x + W1 x * (2 * (2 * U x - 2 * T x) * SH x + 2 * SH x)
      = 2 * x ^ 5 * (1 + x ^ 2) * (1 - x + x ^ 2) * (1 - 2 * x + 2 * x ^ 2)
          / ((1 - x) ^ 3 * D x ^ 2) := by
  rw [SH_closed hx hD]
  unfold T U W1 W2
  field_simp
  unfold D
  ring

end Field

/-- Theorem 1's algebra as an identity in `ℚ(x)`. -/
theorem theorem1_ratFunc :
    let x : RatFunc ℚ := RatFunc.X
    2 * T x * W2 x * SH x
      + W1 x * (2 * (2 * U x - 2 * T x) * SH x - 3 * SH2 x + 2 * SH x) = L1 x :=
  theorem1_algebra ratFunc_one_sub_X_ne ratFunc_one_add_X_ne ratFunc_D_ne

/-! ### The coefficients -/

/-- The brute-force counts of 1-gap polyominoes with `n = 0, …, 20` cells. -/
def counts : List ℤ :=
  [0, 0, 0, 0, 0, 2, 20, 128, 659, 2988, 12505, 49626, 189840, 707316, 2584083, 9298810,
   33062743, 116418254, 406631626, 1410695868, 4865752993]

open PowerSeries in
/-- Any power series satisfying the equation of Theorem 1 has the brute-force counts as its
first 21 coefficients. -/
theorem L1_coeffs (f : ℤ⟦X⟧)
    (hf : f * ((1 - X ^ 2) ^ 3 * (1 - 5 * X + 7 * X ^ 2 - 4 * X ^ 3) ^ 2)
      = X ^ 5 * (2 + 3 * X ^ 3 - 4 * X ^ 4 + X ^ 5 + 2 * X ^ 6 - 7 * X ^ 7 + 4 * X ^ 8 + X ^ 9))
    (n : ℕ) (hn : n < 21) : coeff n f = counts.getD n 0 := by
  set den : ℤ⟦X⟧ := (1 - X ^ 2) ^ 3 * (1 - 5 * X + 7 * X ^ 2 - 4 * X ^ 3) ^ 2 with hden
  let S : ℤ⟦X⟧ := 2 * X ^ 5 + 20 * X ^ 6 + 128 * X ^ 7 + 659 * X ^ 8 + 2988 * X ^ 9
    + 12505 * X ^ 10 + 49626 * X ^ 11 + 189840 * X ^ 12 + 707316 * X ^ 13 + 2584083 * X ^ 14
    + 9298810 * X ^ 15 + 33062743 * X ^ 16 + 116418254 * X ^ 17 + 406631626 * X ^ 18
    + 1410695868 * X ^ 19 + 4865752993 * X ^ 20
  let R : ℤ⟦X⟧ := -16699166028 + 109929885397 * X - 224787982216 * X ^ 2 + 30769497598 * X ^ 3
    + 524647908960 * X ^ 4 - 674035757274 * X ^ 5 - 58224173474 * X ^ 6 + 738191432290 * X ^ 7
    - 474847620966 * X ^ 8 - 127003010121 * X ^ 9 + 249911033720 * X ^ 10 - 77852047888 * X ^ 11
  have hS : (S - f) * den = X ^ 21 * R := by
    rw [sub_mul, hf, hden]
    simp only [S, R]
    ring
  have hu : IsUnit den := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [hden]
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hfS : f = S - X ^ 21 * (R * v) := by
    have : S - f = X ^ 21 * (R * v) := by
      calc S - f = (S - f) * (den * v) := by rw [hv, mul_one]
        _ = ((S - f) * den) * v := by ring
        _ = _ := by rw [hS]; ring
    rw [← this]; ring
  have hnum (m k : ℕ) [m.AtLeastTwo] :
      coeff n ((OfNat.ofNat m : ℤ⟦X⟧) * X ^ k) = if n = k then (OfNat.ofNat m : ℤ) else 0 := by
    have : (OfNat.ofNat m : ℤ⟦X⟧) = C (OfNat.ofNat m : ℤ) := by simp
    rw [this, coeff_C_mul, coeff_X_pow]
    simp
  rw [hfS, map_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_zero]
  simp only [S, map_add, hnum]
  interval_cases n <;> simp [counts]

end Gaps
