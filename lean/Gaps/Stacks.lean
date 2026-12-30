import Mathlib

/-!
# Lemma 2: the algebra of stacks

`T`, `U` and the middle-stack weights `K00 K10 K01 K11` from `gap-theorems.md`.
The identities hold in any field, wherever `1 - x ≠ 0` and `D x ≠ 0`; the last
section specialises them to the field of rational functions over `ℚ`.
-/

namespace Gaps

section Field
variable {K : Type*} [Field K]

/-- `D(x) = 1 - 5x + 7x² - 4x³`. -/
def D (x : K) : K := 1 - 5 * x + 7 * x ^ 2 - 4 * x ^ 3

/-- Temperley's generating function for stacks. -/
def T (x : K) : K := x * (1 - x) ^ 3 / D x

/-- Stacks weighted by the length of their last row. -/
def U (x : K) : K := x * (1 - 2 * x + 2 * x ^ 2) / D x

theorem T_eq {x : K} (hx : 1 - x ≠ 0) (hD : D x ≠ 0) :
    T x = x / (1 - x) * (1 + U x) + x ^ 2 / (1 - x) ^ 2 * T x := by
  unfold T U
  field_simp
  unfold D
  ring

theorem U_eq {x : K} (hx : 1 - x ≠ 0) (hD : D x ≠ 0) :
    U x = x / (1 - x) ^ 2 * (1 + U x) + 2 * x ^ 2 / (1 - x) ^ 3 * T x := by
  unfold T U
  field_simp
  unfold D
  ring

/-- The two linear equations have no other solution. -/
theorem stack_system_unique {x t u : K} (hx : 1 - x ≠ 0) (hD : D x ≠ 0)
    (ht : t = x / (1 - x) * (1 + u) + x ^ 2 / (1 - x) ^ 2 * t)
    (hu : u = x / (1 - x) ^ 2 * (1 + u) + 2 * x ^ 2 / (1 - x) ^ 3 * t) :
    t = T x ∧ u = U x := by
  have e1 : t * (1 - x) ^ 2 = x * (1 - x) * (1 + u) + x ^ 2 * t := by
    calc t * (1 - x) ^ 2
        = (x / (1 - x) * (1 + u) + x ^ 2 / (1 - x) ^ 2 * t) * (1 - x) ^ 2 := by rw [← ht]
      _ = _ := by field_simp
  have e2 : u * (1 - x) ^ 3 = x * (1 - x) * (1 + u) + 2 * x ^ 2 * t := by
    calc u * (1 - x) ^ 3
        = (x / (1 - x) ^ 2 * (1 + u) + 2 * x ^ 2 / (1 - x) ^ 3 * t) * (1 - x) ^ 3 := by rw [← hu]
      _ = _ := by field_simp
  constructor
  · unfold T
    rw [eq_div_iff hD]
    apply mul_left_cancel₀ hx
    unfold D
    linear_combination ((1 - x) ^ 3 - x * (1 - x)) * e1 + x * (1 - x) * e2
  · unfold U
    rw [eq_div_iff hD]
    apply mul_left_cancel₀ hx
    unfold D
    linear_combination 2 * x ^ 2 * e1 + (1 - 2 * x) * e2

/-- `α - β = (1 - x)²(1 - 3x + x²) / D`. -/
theorem alpha_sub_beta {x : K} (hD : D x ≠ 0) :
    1 + U x - T x = (1 - x) ^ 2 * (1 - 3 * x + x ^ 2) / D x := by
  unfold T U
  field_simp
  unfold D
  ring

/-! ### Middle stacks -/

def K00 (x : K) : K := -((1 - x) * (1 - 4 * x + 2 * x ^ 2 - x ^ 3)) / D x
def K10 (x : K) : K := (1 - x) ^ 2 * (1 - 3 * x + x ^ 2) / D x
def K01 (x : K) : K := (1 - x) ^ 2 * (1 - 3 * x + x ^ 2) / D x
def K11 (x : K) : K := x * (1 - x) ^ 3 / D x

/-- With top row `a` fixed, write the weight of a middle stack with bottom row `c`
as `xᵃ xᶜ (q - p + p c)`, `p = K01 + K11 a`, `q = K00 + K01 + (K10 + K11) a`.
The stack recurrence `G_c = xᶜ ((a + c - 1) + Σ_b G_b (b + c - 1))` is equivalent to
these two equations. -/
theorem middle_system {x : K} (hx : 1 - x ≠ 0) (hD : D x ≠ 0) (a : K) :
    let p := K01 x + K11 x * a
    let q := K00 x + K01 x + (K10 x + K11 x) * a
    p = 1 + (q * (x / (1 - x)) + p * (x ^ 2 / (1 - x) ^ 2)) ∧
    q = a + (q * (x / (1 - x) ^ 2) + p * (2 * x ^ 2 / (1 - x) ^ 3)) := by
  constructor
  · simp only [K00, K10, K01, K11]
    field_simp
    unfold D
    ring
  · simp only [K00, K10, K01, K11]
    field_simp
    unfold D
    ring

end Field

/-! ### As rational functions over `ℚ` -/

section RatFunc
open Polynomial

theorem ratFunc_one_sub_X_ne : (1 : RatFunc ℚ) - RatFunc.X ≠ 0 := by
  have h : (1 : RatFunc ℚ) - RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) (1 - X) := by simp
  rw [h, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
  intro h0
  simpa using congrArg (Polynomial.eval 0) h0

theorem ratFunc_one_add_X_ne : (1 : RatFunc ℚ) + RatFunc.X ≠ 0 := by
  have h : (1 : RatFunc ℚ) + RatFunc.X = algebraMap ℚ[X] (RatFunc ℚ) (1 + X) := by simp
  rw [h, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
  intro h0
  simpa using congrArg (Polynomial.eval 0) h0

theorem ratFunc_D_ne : D (RatFunc.X : RatFunc ℚ) ≠ 0 := by
  have h : D (RatFunc.X : RatFunc ℚ)
      = algebraMap ℚ[X] (RatFunc ℚ) (1 - 5 * X + 7 * X ^ 2 - 4 * X ^ 3) := by
    have c (n : ℕ) [n.AtLeastTwo] :
        algebraMap ℚ[X] (RatFunc ℚ) (OfNat.ofNat n) = OfNat.ofNat n := map_ofNat _ n
    simp only [D, map_sub, map_add, map_mul, map_pow, map_one, c, RatFunc.algebraMap_X]
  rw [h, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
  intro h0
  simpa using congrArg (Polynomial.eval 0) h0

/-- **Lemma 2, algebra.** Over `ℚ(x)` the stack equations have exactly one solution, `(T, U)`. -/
theorem lemma2_ratFunc (t u : RatFunc ℚ) :
    (t = RatFunc.X / (1 - RatFunc.X) * (1 + u) + RatFunc.X ^ 2 / (1 - RatFunc.X) ^ 2 * t ∧
     u = RatFunc.X / (1 - RatFunc.X) ^ 2 * (1 + u)
          + 2 * RatFunc.X ^ 2 / (1 - RatFunc.X) ^ 3 * t) ↔
    t = T RatFunc.X ∧ u = U RatFunc.X := by
  constructor
  · rintro ⟨ht, hu⟩
    exact stack_system_unique ratFunc_one_sub_X_ne ratFunc_D_ne ht hu
  · rintro ⟨rfl, rfl⟩
    exact ⟨T_eq ratFunc_one_sub_X_ne ratFunc_D_ne, U_eq ratFunc_one_sub_X_ne ratFunc_D_ne⟩

end RatFunc
end Gaps
