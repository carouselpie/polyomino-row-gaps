import Mathlib

/-!
# The strength is never zero

`Rk σ w k` is the weighted sum over all alternating shapes with `k` gaps, as a recursion. All
`σ j` are positive and `|w| = 1`. If `w ≠ -1`, consecutive values have a ratio `α + β w` with
`α > 0` and `β ≥ 0`, so no value is zero.
-/

namespace Gaps

noncomputable def Rk (σ : ℕ → ℝ) (w : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 3 * (σ 1 : ℂ) ^ 2
  | k + 2 => 3 * (σ (k + 2) : ℂ) ^ 2 * Rk σ w (k + 1) + σ (k + 1) * σ (k + 2) * w * Rk σ w k

theorem cone_ne {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ -1) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) :
    (α : ℂ) + β * w ≠ 0 := by
  intro h
  have h1 : (β : ℂ) * w = -α := by linear_combination h
  have h2 : β = α := by
    have := congrArg norm h1
    rw [norm_mul, hw, mul_one, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hβ, Real.norm_of_nonneg hα.le] at this
    exact this
  rw [h2] at h1
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  exact hw1 (mul_left_cancel₀ hα' (by rw [h1]; ring))

theorem Rk_ne {σ : ℕ → ℝ} {w : ℂ} {K : ℕ} (hσ : ∀ j, 1 ≤ j → j ≤ K → 0 < σ j) (hw : ‖w‖ = 1)
    (hw1 : w ≠ -1) : ∀ k ≤ K, Rk σ w k ≠ 0 := by
  have key : ∀ k, k + 1 ≤ K → Rk σ w k ≠ 0 ∧ ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧
      Rk σ w (k + 1) = (α + β * w) * Rk σ w k := by
    intro k
    induction k with
    | zero =>
      intro h
      refine ⟨one_ne_zero, 3 * σ 1 ^ 2, 0, by have := hσ 1 le_rfl h; positivity, le_rfl, ?_⟩
      simp [Rk]
    | succ k ih =>
      intro h
      obtain ⟨h0, α, β, hα, hβ, e⟩ := ih (by omega)
      have ht := cone_ne hw hw1 hα hβ
      have h1 : Rk σ w (k + 1) ≠ 0 := by rw [e]; exact mul_ne_zero ht h0
      have s1 := hσ (k + 1) (by omega) (by omega); have s2 := hσ (k + 2) (by omega) h
      have hN : 0 < Complex.normSq (α + β * w) := Complex.normSq_pos.2 ht
      set N := Complex.normSq (α + β * w) with hNd
      have hww : (starRingEnd ℂ) w * w = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
      have hconj : ((α : ℂ) + β * w) * (α + β * (starRingEnd ℂ) w) = N := by
        rw [hNd, ← Complex.mul_conj]; simp
      refine ⟨h1, 3 * σ (k + 2) ^ 2 + σ (k + 1) * σ (k + 2) * β / N,
        σ (k + 1) * σ (k + 2) * α / N, by positivity, by positivity, ?_⟩
      have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      have hr : Rk σ w k = (α + β * (starRingEnd ℂ) w) / N * Rk σ w (k + 1) := by
        rw [div_mul_eq_mul_div, eq_div_iff hN', e]; linear_combination -(Rk σ w k) * hconj
      change 3 * (σ (k + 2) : ℂ) ^ 2 * Rk σ w (k + 1) + σ (k + 1) * σ (k + 2) * w * Rk σ w k = _
      rw [hr]; push_cast
      linear_combination (σ (k + 1) * σ (k + 2) * β / N * Rk σ w (k + 1) : ℂ) * hww
  intro k hk
  cases k with
  | zero => exact one_ne_zero
  | succ k =>
    obtain ⟨h0, α, β, hα, hβ, e⟩ := key k hk
    rw [e]; exact mul_ne_zero (cone_ne hw hw1 hα hβ) h0

/-- The one remaining case: sixth roots of unity. -/
theorem Rk_six {σ : ℕ → ℝ} (h1 : σ 1 = 1) (h2 : σ 2 = 1 / 3) (h3 : σ 3 = 1 / 4) (h4 : σ 4 = 1 / 3)
    (h5 : σ 5 = 1) : Rk σ (-1) 5 = -1 / 4 := by
  simp only [Rk, h1, h2, h3, h4, h5]; push_cast; norm_num

end Gaps
