import Gaps.OneGap

/-!
# The geometric sums are real sums

For real `|x| < 1` with `D x ≠ 0`, the closed forms used in Lemma 2 and in step 5 of
Theorem 1 are the values of the convergent series they stand for.
-/

namespace Gaps
open Finset

variable {r x : ℝ}

theorem hasSum_g0 (hr : |r| < 1) : HasSum (fun n : ℕ => r ^ (n + 1)) (g0 r) := by
  have h := (hasSum_geometric_of_abs_lt_one hr).mul_left r
  convert h using 1
  · funext n; ring
  · unfold g0; ring

theorem hasSum_g1 (hr : |r| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * r ^ (n + 1)) (g1 r) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1
    (by simpa [Real.norm_eq_abs] using hr)).mul_left r
  convert h using 1
  · funext n; simp only [Nat.choose_one_right]; push_cast; ring
  · unfold g1; norm_num; ring

theorem hasSum_g2 (hr : |r| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ (n + 1)) (g2 r) := by
  have hr1 : 1 - r ≠ 0 := by have := (abs_lt.mp hr).2; linarith
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs] using hr
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left (2 * r)).sub
    ((hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left r)
  convert h using 1
  · funext n; rw [Nat.cast_choose_two]; simp only [Nat.choose_one_right]; push_cast; ring
  · unfold g2; field_simp; ring

/-- `F_c = xᶜ ((α - β) + β c)`: stacks whose last row has `c` cells. -/
noncomputable def F (x : ℝ) (c : ℕ) : ℝ := x ^ c * ((1 + U x - T x) + T x * c)

theorem hasSum_F (hx : |x| < 1) (hD : D x ≠ 0) :
    HasSum (fun n : ℕ => F x (n + 1)) (T x) := by
  have hx1 : 1 - x ≠ 0 := by have := (abs_lt.mp hx).2; linarith
  have h := ((hasSum_g0 hx).mul_left (1 + U x - T x)).add ((hasSum_g1 hx).mul_left (T x))
  convert h using 1
  · funext n; unfold F; push_cast; ring
  · unfold g0 g1 T U; field_simp; unfold D; ring

theorem hasSum_mul_F (hx : |x| < 1) (hD : D x ≠ 0) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * F x (n + 1)) (U x) := by
  have hx1 : 1 - x ≠ 0 := by have := (abs_lt.mp hx).2; linarith
  have h := ((hasSum_g1 hx).mul_left (1 + U x - T x)).add ((hasSum_g2 hx).mul_left (T x))
  convert h using 1
  · funext n; unfold F; push_cast; ring
  · unfold g1 g2 T U; field_simp; unfold D; ring

/-- The stack recurrence `F_c = xᶜ (1 + Σ_{b ≥ 1} F_b (b + c - 1))`. -/
theorem F_recurrence (hx : |x| < 1) (hD : D x ≠ 0) (c : ℕ) :
    F x c = x ^ c * (1 + ∑' n : ℕ, F x (n + 1) * (((n : ℝ) + 1) + c - 1)) := by
  have h := (hasSum_mul_F hx hD).add ((hasSum_F hx hD).mul_left ((c : ℝ) - 1))
  have h' : HasSum (fun n : ℕ => F x (n + 1) * (((n : ℝ) + 1) + c - 1))
      (U x + (c - 1) * T x) := by
    convert h using 1; funext n; ring
  rw [h'.tsum_eq]; unfold F; ring

/-- `H_g`: stacks weighted by the number of ways their last row bridges a gap of size `g`. -/
noncomputable def H (x : ℝ) (g : ℕ) : ℝ := x ^ g * (P x + Q x * g)

/-- `Σ_c F_c · max(c - g - 1, 0) = x^g (P + Q g)`. The subtraction is in `ℕ`, so it is
already cut off at `0`. -/
theorem hasSum_H (hx : |x| < 1) (g : ℕ) :
    HasSum (fun c : ℕ => F x c * ((c - (g + 1) : ℕ) : ℝ)) (H x g) := by
  rw [← hasSum_nat_add_iff' (g + 2)]
  have hz : ∑ i ∈ range (g + 2), F x i * ((i - (g + 1) : ℕ) : ℝ) = 0 := by
    apply sum_eq_zero
    intro i hi
    have : i - (g + 1) = 0 := by have := mem_range.mp hi; omega
    simp [this]
  rw [hz, sub_zero]
  have h := (((hasSum_g1 hx).mul_left (1 + U x + T x * g)).add
    ((hasSum_g2 hx).mul_left (T x))).mul_left (x ^ (g + 1))
  convert h using 1
  · funext n
    have : n + (g + 2) - (g + 1) = n + 1 := by omega
    rw [this]; unfold F; push_cast; ring
  · unfold H P Q; ring

theorem hasSum_SH (hx : |x| < 1) : HasSum (fun n : ℕ => H x (n + 1)) (SH x) := by
  have h := ((hasSum_g0 hx).mul_left (P x)).add ((hasSum_g1 hx).mul_left (Q x))
  convert h using 1
  · funext n; unfold H; push_cast; ring
  · rfl

theorem hasSum_SH2 (hx : |x| < 1) : HasSum (fun n : ℕ => H x (n + 1) ^ 2) (SH2 x) := by
  have hx2 : |x ^ 2| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx two_ne_zero
  have h := (((hasSum_g0 hx2).mul_left (P x ^ 2)).add
    ((hasSum_g1 hx2).mul_left (2 * P x * Q x))).add ((hasSum_g2 hx2).mul_left (Q x ^ 2))
  convert h using 1
  · funext n; unfold H; push_cast; ring
  · rfl

/-- Pairs `a, b ≥ 1` with `a + b = n + 2`: there are `n + 1` of them. -/
theorem hasSum_W1 (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ (n + 2)) (W1 x) := by
  have h := (hasSum_g1 hx).mul_left x
  convert h using 1
  · funext n; ring
  · unfold W1 g1; ring

theorem hasSum_W2 (hx : |x| < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((n : ℝ) + 2) * x ^ (n + 2)) (W2 x) := by
  have hx1 : 1 - x ≠ 0 := by have := (abs_lt.mp hx).2; linarith
  have h := ((hasSum_g2 hx).mul_left x).add ((hasSum_g1 hx).mul_left x)
  convert h using 1
  · funext n; ring
  · unfold W2 g1 g2; field_simp; ring

/-- Weight of the upper (or lower) stacks touching some bar, for `a + b = w` and gap `g`.
The empty stack counts as `1`. -/
noncomputable def A (x : ℝ) (w g : ℕ) : ℝ := 1 + (w * T x + (2 * U x - 2 * T x) - H x g)

/-- `A` from Lemma 2: `Σ_c F_c ((a + c - 1) + (b + c - 1) - max(c - g - 1, 0))`, plus the
empty stack. -/
theorem hasSum_A (hx : |x| < 1) (hD : D x ≠ 0) (a b g : ℕ) :
    HasSum (fun n : ℕ => F x (n + 1) *
        (((a : ℝ) + (n + 1) - 1) + (b + (n + 1) - 1) - ((n + 1 - (g + 1) : ℕ) : ℝ)))
      (A x (a + b) g - 1) := by
  have hH : HasSum (fun n : ℕ => F x (n + 1) * ((n + 1 - (g + 1) : ℕ) : ℝ)) (H x g) := by
    have := (hasSum_nat_add_iff' 1).mpr (hasSum_H hx g)
    simpa using this
  have h := (((hasSum_F hx hD).mul_left ((a : ℝ) + b - 2)).add
    ((hasSum_mul_F hx hD).mul_left 2)).sub hH
  convert h using 1
  · funext n; ring
  · unfold A; push_cast; ring

/-- **Theorem 1, step 5 in full.** Summing `x^(a+b) (B A + (A - B) B)` over the pairs
`a + b = n + 2` and then over the gap sizes `g + 1 ≥ 1` gives the stated closed form.
Here `B = H_g` counts the stacks that touch both bars. -/
theorem theorem1_sum (hx : |x| < 1) (hD : D x ≠ 0) :
    ∃ s : ℕ → ℝ,
      (∀ g : ℕ, HasSum (fun n : ℕ => ((n : ℝ) + 1) * x ^ (n + 2) *
        (H x (g + 1) * A x (n + 2) (g + 1)
          + (A x (n + 2) (g + 1) - H x (g + 1)) * H x (g + 1))) (s g)) ∧
      HasSum s (L1 x) := by
  have hx1 : 1 - x ≠ 0 := by have := (abs_lt.mp hx).2; linarith
  have hx2 : 1 + x ≠ 0 := by have := (abs_lt.mp hx).1; linarith
  refine ⟨fun g => 2 * T x * W2 x * H x (g + 1)
    + W1 x * (2 * (2 * U x - 2 * T x) * H x (g + 1) - 3 * H x (g + 1) ^ 2 + 2 * H x (g + 1)),
    fun g => ?_, ?_⟩
  · have h := ((hasSum_W2 hx).mul_left (2 * T x * H x (g + 1))).add
      ((hasSum_W1 hx).mul_left
        (2 * (2 * U x - 2 * T x) * H x (g + 1) - 3 * H x (g + 1) ^ 2 + 2 * H x (g + 1)))
    convert h using 1
    · funext n; unfold A; push_cast; ring
    · ring
  · rw [← theorem1_algebra hx1 hx2 hD]
    have h := ((hasSum_SH hx).mul_left (2 * T x * W2 x)).add
      ((((hasSum_SH hx).mul_left (2 * (2 * U x - 2 * T x))).sub
        ((hasSum_SH2 hx).mul_left 3)).add ((hasSum_SH hx).mul_left 2) |>.mul_left (W1 x))
    convert h using 1

end Gaps
