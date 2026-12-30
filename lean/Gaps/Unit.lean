import Gaps.Value
import Gaps.Series

/-! # `D` has no zero on the unit circle -/

namespace Gaps
open PowerSeries

theorem D_ne {z : ℂ} (hz : ‖z‖ = 1) : 1 - 5 * z + 7 * z ^ 2 - 4 * z ^ 3 ≠ 0 := by
  intro h
  have h1 : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
  have h2 := congrArg (starRingEnd ℂ) h
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, map_zero] at h2
  set y := (starRingEnd ℂ) z
  have h3 : z ^ 3 - 5 * z ^ 2 + 7 * z - 4 = 0 := by
    linear_combination z ^ 3 * h2 + (5 * z ^ 2 - 7 * z * (y * z + 1) + 4 * ((y * z) ^ 2 + y * z + 1)) * h1
  have : (34 : ℂ) = 0 := by
    linear_combination (-11 * z ^ 2 + 32 * z + 10) * h + (-44 * z ^ 2 - 15 * z - 6) * h3
  norm_num at this

theorem val_D (z : ℂ) : Val z (Dp : ℤ⟦X⟧) (1 - 5 * z + 7 * z ^ 2 - 4 * z ^ 3) := by
  have := Val.poly (z := z) Dp
  have e : Polynomial.aeval z Dp = 1 - 5 * z + 7 * z ^ 2 - 4 * z ^ 3 := by simp [Dp, map_ofNat]
  rwa [e] at this

theorem val_X (z : ℂ) : Val z (X : ℤ⟦X⟧) z := by simpa using Val.X_pow (z := z) 1
theorem val_1X (z : ℂ) : Val z (1 - X : ℤ⟦X⟧) (1 - z) := Val.one.sub (val_X z)

end Gaps
