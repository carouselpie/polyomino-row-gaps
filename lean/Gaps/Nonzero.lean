import Gaps.Pole

/-!
# Theorem 3 (b): a new pole for every number of gaps

`Lk_pole`: for every `k ≥ 1` and every primitive `(k+1)`-th root of unity `z`, the series `L_k` has a
pole of order exactly 3 at `z`, and no `L_j` with `j < k` has a pole there.
-/

namespace Gaps
open PowerSeries

theorem root_facts {z : ℂ} {k : ℕ} (hk : 1 ≤ k) (hz : IsPrimitiveRoot z (k + 1)) :
    ‖z‖ = 1 ∧ z ≠ 1 ∧ z ≠ 0 :=
  ⟨hz.norm'_eq_one (by omega), hz.ne_one (by omega), hz.ne_zero (by omega)⟩

theorem sig_pos {z : ℂ} {k j : ℕ} (hz : IsPrimitiveRoot z (k + 1)) (h1 : 1 ≤ j) (h2 : j ≤ k) :
    0 < sig z j := by
  refine inv_pos.2 (Complex.normSq_pos.2 (sub_ne_zero.2 fun h => ?_))
  have := Nat.le_of_dvd h1 ((hz.pow_eq_one_iff_dvd _).1 h.symm); omega

/-- The values at sixth roots of unity. -/
theorem sig_six {z : ℂ} (hz1 : ‖z‖ = 1) (h : z ^ 2 - z + 1 = 0) :
    sig z 1 = 1 ∧ sig z 2 = 1 / 3 ∧ sig z 3 = 1 / 4 ∧ sig z 4 = 1 / 3 ∧ sig z 5 = 1 := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.normSq_eq_norm_sq z; rw [hz1, Complex.normSq_apply] at this; linarith
  have h0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  have hc : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
  have hre : z.re = 1 / 2 := by
    have : (starRingEnd ℂ) z = 1 - z := by
      apply mul_right_cancel₀ h0; rw [hc]; linear_combination h
    have := congrArg Complex.re this
    simp at this; linarith
  have h3 : z ^ 3 = -1 := by linear_combination (z + 1) * h
  have e2 : 1 - z ^ 2 = 2 - z := by linear_combination -h
  have e3 : 1 - z ^ 3 = 2 := by rw [h3]; norm_num
  have e4 : 1 - z ^ 4 = 1 + z := by linear_combination -z * h3
  have e5 : 1 - z ^ 5 = z := by linear_combination -z ^ 2 * h3 + h
  have him : z.im * z.im = 3 / 4 := by rw [hre] at hn; linarith
  unfold sig
  rw [pow_one, e2, e3, e4, e5]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, hre, zero_sub, zero_add,
    neg_mul_neg, him]
  norm_num

theorem Rk_ne_zero {z : ℂ} {k : ℕ} (hk : 1 ≤ k) (hz : IsPrimitiveRoot z (k + 1)) :
    Rk (sig z) (z ^ (-3 : ℤ)) k ≠ 0 := by
  obtain ⟨hz1, _, h0⟩ := root_facts hk hz
  by_cases hw : z ^ (-3 : ℤ) = -1
  · have h3 : z ^ 3 = -1 := by
      have : z ^ (-3 : ℤ) * z ^ 3 = 1 := by
        rw [zpow_neg]; exact inv_mul_cancel₀ (pow_ne_zero 3 h0)
      rw [hw] at this; linear_combination -this
    have h6 : z ^ 6 = 1 := by linear_combination (z ^ 3 - 1) * h3
    have hd := (hz.pow_eq_one_iff_dvd _).1 h6
    have hnd : ¬ (k + 1) ∣ 3 := fun h => by
      have := (hz.pow_eq_one_iff_dvd _).2 h; rw [h3] at this; norm_num at this
    have hle := Nat.le_of_dvd (by norm_num) hd
    have hk' : k = 1 ∨ k = 5 := by
      have : k ≤ 5 := by omega
      interval_cases k <;> simp_all
    rcases hk' with rfl | rfl
    · have := sig_pos hz le_rfl le_rfl
      have : (sig z 1 : ℂ) ≠ 0 := by exact_mod_cast this.ne'
      simp only [Rk]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
    · have hne : z + 1 ≠ 0 := fun h => by
        have : z ^ 2 = 1 := by linear_combination (z - 1) * h
        have := Nat.le_of_dvd (by norm_num) ((hz.pow_eq_one_iff_dvd _).1 this); omega
      have h : z ^ 2 - z + 1 = 0 := by
        apply mul_left_cancel₀ hne; linear_combination h3
      obtain ⟨s1, s2, s3, s4, s5⟩ := sig_six hz1 h
      rw [hw, Rk_six s1 s2 s3 s4 s5]; norm_num
  · refine Rk_ne (K := k) (fun j h1 h2 => sig_pos hz h1 h2) ?_ hw k le_rfl
    rw [norm_zpow, hz1, one_zpow]

theorem strength_ne {z : ℂ} {k : ℕ} (hk : 1 ≤ k) (hz : IsPrimitiveRoot z (k + 1)) :
    tv z ^ 2 * (2 * z⁻¹ * (sig z 1 : ℂ) ^ k * Rk (sig z) (z ^ (-3 : ℤ)) k) ≠ 0 := by
  obtain ⟨hz1, hz2, h0⟩ := root_facts hk hz
  have h1 : (sig z 1 : ℂ) ≠ 0 := by exact_mod_cast (sig_pos hz le_rfl hk).ne'
  have ht : tv z ≠ 0 :=
    div_ne_zero (mul_ne_zero h0 (pow_ne_zero 3 (sub_ne_zero.2 hz2.symm))) (D_ne hz1)
  exact mul_ne_zero (pow_ne_zero 2 ht) (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (inv_ne_zero h0)) (pow_ne_zero k h1)) (Rk_ne_zero hk hz))

/-- **Theorem 3 (b).** -/
theorem Lk_pole {z : ℂ} {k : ℕ} (hk : 1 ≤ k) (hz : IsPrimitiveRoot z (k + 1)) :
    (∃ c ≠ 0, Val z ((1 - X ^ (k + 1)) ^ 3 * Lk k) c) ∧ ∀ j < k, ∃ c, Val z (Lk j) c := by
  obtain ⟨hz1, hz2, _⟩ := root_facts hk hz
  exact ⟨⟨_, strength_ne hk hz, Lk_strength hz1 hz2 hk hz⟩, Lk_rg hz1 hz2 hz⟩

end Gaps
