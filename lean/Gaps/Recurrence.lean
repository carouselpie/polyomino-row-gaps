import Mathlib

/-!
# Series in `y` with a linear differential equation

`Q j` are polynomials in `y` whose coefficients are polynomials in `x`. A differential equation
`Σ Q_j ∂_y^j G = 0` is a recurrence for the coefficients of `G` in `y`.
-/

namespace Gaps
open PowerSeries

/-- `G(x, y)`, a power series in `y` over the power series in `x`, satisfies a nontrivial linear
differential equation in `y` whose coefficients are polynomials in `x` and `y`. Every D-finite series
in two variables has this property. -/
def DFiniteY (G : ℂ⟦X⟧⟦X⟧) : Prop :=
  ∃ (r : ℕ) (Q : ℕ → Polynomial (Polynomial ℂ)), (∃ j ≤ r, Q j ≠ 0) ∧
    ∑ j ∈ Finset.range (r + 1),
      (((Q j).map (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) : Polynomial ℂ⟦X⟧) : ℂ⟦X⟧⟦X⟧) *
        (⇑(PowerSeries.derivative (R := ℂ⟦X⟧)))^[j] G = 0

theorem coeff_iter_deriv {R : Type*} [CommRing R] (G : R⟦X⟧) (j n : ℕ) :
    coeff n ((⇑(PowerSeries.derivative (R := R)))^[j] G) = ((n + j).descFactorial j : R) * coeff (n + j) G := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih, show n + 1 + j = n + (j + 1) by ring,
      Nat.descFactorial_succ, show n + (j + 1) - j = n + 1 by omega]
    push_cast; ring

/-- The recurrence: the coefficient of `y^N`. -/
theorem recurrence {G : ℂ⟦X⟧⟦X⟧} {r D : ℕ} {Q : ℕ → Polynomial (Polynomial ℂ)}
    (hD : ∀ j ≤ r, (Q j).natDegree < D)
    (h : ∑ j ∈ Finset.range (r + 1),
      (((Q j).map (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) : Polynomial ℂ⟦X⟧) : ℂ⟦X⟧⟦X⟧) *
        (⇑(PowerSeries.derivative (R := ℂ⟦X⟧)))^[j] G = 0) (N : ℕ) (hN : D ≤ N) :
    ∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range D,
      (((Q j).coeff a : Polynomial ℂ) : ℂ⟦X⟧) * (((N - a + j).descFactorial j : ℂ⟦X⟧) *
        coeff (N - a + j) G) = 0 := by
  have h := congrArg (coeff N) h
  rw [map_sum, map_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ r := by have := Finset.mem_range.1 hj; omega
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_subset (Finset.range_mono (show D ≤ N + 1 by omega))]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_iter_deriv, Polynomial.coeff_coe, Polynomial.coeff_map]; rfl
  · intro a _ ha
    have ha : D ≤ a := by simpa using ha
    simp only
    rw [Polynomial.coeff_coe, Polynomial.coeff_map,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hD j hj).trans_le ha), map_zero, zero_mul]

/-- Falling factorials are independent: a combination that vanishes at infinitely many integers
has only zero coefficients. -/
theorem fall_indep (r : ℕ) (c : ℕ → ℂ) {A : Set ℕ} (hA : A.Infinite)
    (h : ∀ k ∈ A, ∑ j ∈ Finset.range (r + 1), c j * (k.descFactorial j : ℂ) = 0) :
    ∀ j ≤ r, c j = 0 := by
  set B : Polynomial ℂ := ∑ j ∈ Finset.range (r + 1), Polynomial.C (c j) * descPochhammer ℂ j with hB
  have hB0 : B = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot B ((hA.image (f := fun n : ℕ => (n : ℂ))
      (fun a _ b _ h => Nat.cast_injective (R := ℂ) h)).mono ?_)
    rintro _ ⟨k, hk, rfl⟩
    change B.eval (k : ℂ) = 0
    rw [hB, Polynomial.eval_finsetSum, ← h k hk]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  by_contra hne
  push Not at hne
  obtain ⟨j₀, hj₀, hc₀⟩ := hne
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image
    ((Finset.range (r + 1)).filter fun j => c j ≠ 0) id
    ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hc₀⟩⟩
  obtain ⟨hjr, hcj⟩ := Finset.mem_filter.1 hj
  apply hcj
  have hco := congrArg (fun p : Polynomial ℂ => p.coeff j) hB0
  simp only [hB, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero] at hco
  rw [Finset.sum_eq_single j] at hco
  · have hm : (descPochhammer ℂ j).coeff j = 1 := by
      have := (monic_descPochhammer ℂ j).coeff_natDegree
      rwa [descPochhammer_natDegree] at this
    rwa [hm, mul_one] at hco
  · intro i hi hij
    by_cases hci : c i = 0
    · rw [hci, zero_mul]
    · have : i ≤ j := hmax i (Finset.mem_filter.2 ⟨hi, hci⟩)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega), mul_zero]
  · intro h; exact absurd hjr h

end Gaps
