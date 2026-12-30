import Gaps.Pole
import Gaps.Polyomino

/-!
# No gaps: Temperley's formula for actual polyominoes (OEIS A001169)
-/

namespace Gaps
open PowerSeries

theorem ee_zero' {s : List ℕ → Prop} (h1 : s [1]) (f : Finset Cell → ℤ) : EE s 0 f = M [1] f := by
  classical
  have only : ∀ β : List ℕ, Good β → gp β = 0 → β = [1] := fun β hg h0 => by
    have hl := (nc_length hg.2.1 hg.2.2).1
    cases β with
    | nil => exact absurd rfl hg.1
    | cons a t =>
      have ht : t = [] := List.length_eq_zero_iff.1 (by rw [List.length_cons] at hl; omega)
      subst ht
      have h2 := hg.2.2 a (by simp)
      have h3 := sum_sub_one hg.2.2
      simp only [List.length_singleton, List.sum_singleton] at h3
      rw [show a = 1 by omega]
  unfold EE
  rw [Finset.sum_eq_zero (s := rest s 0), add_zero]
  · let b : I1 s 0 := ⟨[1], ⟨by simp, trivial, by simp, by simp⟩, by simp, h1⟩
    have hb : ∀ x : I1 s 0, x = b := fun x =>
      Subtype.ext (only x.1 ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2.1⟩ x.2.2.1)
    rw [Finset.sum_eq_single b (fun x _ h => absurd (hb x) h) fun h => absurd (mem_full1 b) h]
  · intro β hβ
    have := gp_pos_of ⟨β.2.1.1, β.2.1.2.1, β.2.1.2.2.1⟩ β.2.2.1 ((mem_rest β).1 hβ)
    have := β.2.1.2.2.2; omega

/-- **Temperley's formula**: `L_0 = x (1 - x)³ / D`, for polyominoes without gaps. -/
theorem Lk_zero : (Dp : ℤ⟦X⟧) * Lk 0 = X * (1 - X) ^ 3 := by
  have h : Lk 0 = Top0 0 := by
    rw [Lk_id, ee_zero' trivial, ee_zero' (s := One) rfl]; ring
  obtain ⟨i1, _⟩ := top_id 0
  rw [ee_zero' (s := One) rfl, ee_zero' (s := One) rfl] at i1
  obtain ⟨m0, m1, _, _⟩ := bar_moments
  have c3 : (C 3 : ℤ⟦X⟧) = 3 := by simp
  rw [h, i1, c3]
  linear_combination (1 - 3 * X + X ^ 2) * (1 - X) * m0 + X * (1 - X) * m1

theorem zero_eq : Lk 0 - C 5 * (X * Lk 0) + C 7 * (X * (X * Lk 0)) - C 4 * (X * (X * (X * Lk 0))) =
    X - C 3 * (X * X) + C 3 * (X * (X * X)) - X * (X * (X * X)) := by
  have hD : (Dp : ℤ⟦X⟧) = 1 - 5 * X + 7 * X ^ 2 - 4 * X ^ 3 := by
    have : (Dp : ℤ⟦X⟧) = Polynomial.coeToPowerSeries.ringHom Dp := rfl
    rw [this, Dp]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have h := Lk_zero
  rw [hD] at h
  have c3 : (C 3 : ℤ⟦X⟧) = 3 := by simp
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  have c5 : (C 5 : ℤ⟦X⟧) = 5 := by simp
  have c7 : (C 7 : ℤ⟦X⟧) = 7 := by simp
  rw [c3, c4, c5, c7]; linear_combination h

/-- The recurrence of OEIS A001169. -/
theorem count_zero_rec (n : ℕ) :
    (count 0 (n + 5) : ℤ) = 5 * count 0 (n + 4) - 7 * count 0 (n + 3) + 4 * count 0 (n + 2) := by
  have h := congrArg (coeff (n + 5)) zero_eq
  simp only [map_sub, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_X] at h
  simp only [count_eq]
  norm_num at h
  linarith

/-- The first ten terms of OEIS A001169. -/
theorem A001169 : (List.range 11).map (count 0) = [0, 1, 2, 6, 19, 61, 196, 629, 2017, 6466, 20727] := by
  have s1 : ∀ g : ℤ⟦X⟧, coeff 1 (X * g) = coeff 0 g := fun g => coeff_succ_X_mul 0 g
  have s2 : ∀ g : ℤ⟦X⟧, coeff 2 (X * g) = coeff 1 g := fun g => coeff_succ_X_mul 1 g
  have s3 : ∀ g : ℤ⟦X⟧, coeff 3 (X * g) = coeff 2 g := fun g => coeff_succ_X_mul 2 g
  have s4 : ∀ g : ℤ⟦X⟧, coeff 4 (X * g) = coeff 3 g := fun g => coeff_succ_X_mul 3 g
  have c := fun n => congrArg (coeff n) zero_eq
  have h0 := c 0; have h1 := c 1; have h2 := c 2; have h3 := c 3; have h4 := c 4
  simp only [map_sub, map_add, coeff_C_mul, coeff_zero_X_mul, s1, s2, s3, s4, coeff_X] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  simp only [← coeff_zero_eq_constantCoeff_apply, ← count_eq] at h0 h1 h2 h3 h4
  have h5 := count_zero_rec 0; have h6 := count_zero_rec 1; have h7 := count_zero_rec 2
  have h8 := count_zero_rec 3; have h9 := count_zero_rec 4; have h10 := count_zero_rec 5
  norm_num at h5 h6 h7 h8 h9 h10
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons,
    List.nil_append, List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end Gaps
