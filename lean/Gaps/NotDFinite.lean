import Gaps.ComplexVal
import Gaps.Recurrence

/-!
# Theorem 3 (c): the series over all numbers of gaps is not D-finite

`not_dfinite` is about `count k n`, the number of polyominoes with `n` cells and `k` gaps up to
translation, and says that `Σ_{k,n} count k n · x^n y^k` satisfies no nontrivial linear differential
equation in `y` with coefficients in `ℂ[x, y]`.
-/

namespace Gaps
open PowerSeries

/-- The leading coefficient of the recurrence. -/
noncomputable def lead (r D S : ℕ) (Q : ℕ → Polynomial (Polynomial ℂ)) (k : ℕ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range D,
    if j + D - a = S then (Q j).coeff a * Polynomial.C (k.descFactorial j : ℂ) else 0

variable {r D S : ℕ} {Q : ℕ → Polynomial (Polynomial ℂ)}

theorem lead_deg (k : ℕ) : (lead r D S Q k).natDegree ≤
    ∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range D, ((Q j).coeff a).natDegree := by
  unfold lead
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  have h1 := Finset.single_le_sum (f := fun j => ∑ a ∈ Finset.range D, ((Q j).coeff a).natDegree)
    (fun _ _ => Nat.zero_le _) hj
  have h2 := Finset.single_le_sum (f := fun a => ((Q j).coeff a).natDegree)
    (fun _ _ => Nat.zero_le _) ha
  split_ifs
  · exact (Polynomial.natDegree_mul_C_le _ _).trans (h2.trans h1)
  · simp

theorem lead_coeff (k t : ℕ) : (lead r D S Q k).coeff t = ∑ j ∈ Finset.range (r + 1),
    (∑ a ∈ Finset.range D, if j + D - a = S then ((Q j).coeff a).coeff t else 0) *
      (k.descFactorial j : ℂ) := by
  unfold lead
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.finsetSum_coeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [Polynomial.coeff_mul_C]
  · rw [Polynomial.coeff_zero, zero_mul]

theorem lead_root (hD : ∀ j ≤ r, (Q j).natDegree < D)
    (hode : ∑ j ∈ Finset.range (r + 1),
      (((Q j).map (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) : Polynomial ℂ⟦X⟧) : ℂ⟦X⟧⟦X⟧) *
        (⇑(PowerSeries.derivative (R := ℂ⟦X⟧)))^[j] GG = 0)
    (hle : ∀ j a, j < r + 1 → a < D → (Q j).coeff a ≠ 0 → j + D - a ≤ S)
    {k : ℕ} (hk1 : 1 ≤ k) (hkS : S ≤ k) {z : ℂ} (hz : IsPrimitiveRoot z (k + 1)) :
    (lead r D S Q k).eval z = 0 := by
  obtain ⟨⟨c, hc0, hc⟩, hlow⟩ := Lk_pole hk1 hz
  have hrec := recurrence hD hode (k + D - S) (by omega)
  obtain ⟨W, hW⟩ : ∃ W : ℂ⟦X⟧,
      W = PowerSeries.map (Int.castRingHom ℂ) ((1 - X ^ (k + 1)) ^ 3) := ⟨_, rfl⟩
  have hW0 : VC z W 0 := by
    have := (Val.one_sub (z := z) (k + 1)).pow 3
    rw [hz.pow_eq_one, sub_self, zero_pow (by norm_num)] at this
    rw [hW]; exact VC.of_val this
  have hWk : VC z (W * (Lk k).map (Int.castRingHom ℂ)) c := by
    have := VC.of_val hc
    rwa [map_mul, ← hW] at this
  have hterm : ∀ j ∈ Finset.range (r + 1), ∀ a ∈ Finset.range D,
      VC z (W * ((((Q j).coeff a : Polynomial ℂ) : ℂ⟦X⟧) *
        (((k + D - S - a + j).descFactorial j : ℂ⟦X⟧) * coeff (k + D - S - a + j) GG)))
        (c * (if j + D - a = S then (Q j).coeff a * Polynomial.C (k.descFactorial j : ℂ)
          else 0 : Polynomial ℂ).eval z) := by
    intro j hj a ha
    have hj := Finset.mem_range.1 hj
    have ha := Finset.mem_range.1 ha
    rw [coeff_GG]
    by_cases he : j + D - a = S
    · have e : k + D - S - a + j = k := by clear * - he ha hkS; omega
      rw [ite_eq_left he, e]
      exact term_val _ _ hWk
    · rw [ite_eq_right he, Polynomial.eval_zero, mul_zero]
      by_cases hq : (Q j).coeff a = 0
      · rw [hq, Polynomial.coe_zero, zero_mul, mul_zero]; exact VC.zero
      · have hl := hle j a hj ha hq
        obtain ⟨c', hc'⟩ := hlow (k + D - S - a + j) (by clear * - hl he ha hkS; omega)
        exact term_zero _ _ hW0 (VC.of_val hc')
  have hs := VC.sum _ fun j hj => VC.sum _ fun a ha => hterm j hj a ha
  have e1 : ∀ G : ℕ → ℕ → ℂ⟦X⟧, ∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range D, W * G j a =
      W * ∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range D, G j a := fun G => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  have e2 : ∀ G : ℕ → ℕ → ℂ, ∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range D, c * G j a =
      c * ∑ j ∈ Finset.range (r + 1), ∑ a ∈ Finset.range D, G j a := fun G => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [e1, e2, hrec, mul_zero] at hs
  have h0 := hs.unique VC.zero
  unfold lead
  rw [Polynomial.eval_finsetSum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Polynomial.eval_finsetSum _ _ _) ?_
  exact (mul_eq_zero.1 h0).resolve_left hc0

/-- **Theorem 3 (a).** The roots of unity that are poles of `L_k` have order at most `k + 1`. -/
theorem Lk_orders {k m : ℕ} (hm : k + 1 < m) {z : ℂ} (hz : IsPrimitiveRoot z m) :
    ∃ c, Val z (Lk k) c := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact (Lk_pole (by omega) hz).2 k (by omega)

/-- A check of the definition: `1 + y + y² + …` is D-finite, since `(1 - y) G' = G`. -/
theorem dfinite_geom : DFiniteY (mk fun _ => 1) := by
  refine ⟨1, fun j => if j = 0 then -1 else 1 - Polynomial.X, ⟨0, by omega, by simp⟩, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [ite_true, one_ne_zero, ite_false, Function.iterate_zero, id, Function.iterate_one,
    Polynomial.map_neg, Polynomial.map_one, Polynomial.map_sub, Polynomial.map_X, Polynomial.coe_neg,
    Polynomial.coe_one, Polynomial.coe_sub, Polynomial.coe_X]
  ext1 n
  cases n with
  | zero =>
    have h := coeff_derivative (R := ℂ⟦X⟧) (mk fun _ => 1) 0
    rw [coeff_zero_eq_constantCoeff_apply] at h
    simp [sub_mul, h]
  | succ n => simp [sub_mul, coeff_derivative, coeff_succ_X_mul]

/-- **Theorem 3 (c).** The generating function of polyominoes by cells and row gaps is not D-finite. -/
theorem not_dfinite : ¬ DFiniteY (mk fun k => mk fun n => (count k n : ℂ)) := by
  classical
  change ¬ DFiniteY GG
  rintro ⟨r, Q, ⟨j₁, hj₁, hQ⟩, hode⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ j ≤ r, (Q j).natDegree < D :=
    ⟨1 + ∑ j ∈ Finset.range (r + 1), (Q j).natDegree, fun j hj => by
      have : (Q j).natDegree ≤ _ := Finset.single_le_sum (f := fun j => (Q j).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (show j < r + 1 by omega))
      omega⟩
  -- the largest shift
  let I := (Finset.range (r + 1) ×ˢ Finset.range D).filter fun p => (Q p.1).coeff p.2 ≠ 0
  have hI : I.Nonempty := ⟨(j₁, (Q j₁).natDegree), Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hj₁), Finset.mem_range.2 (hD j₁ hj₁)⟩,
    Polynomial.leadingCoeff_ne_zero.2 hQ⟩⟩
  obtain ⟨⟨j₀, a₀⟩, h₀, hmax⟩ := Finset.exists_max_image I (fun p => p.1 + D - p.2) hI
  obtain ⟨h₀1, h₀2⟩ := Finset.mem_filter.1 h₀
  obtain ⟨hj₀, ha₀⟩ := Finset.mem_product.1 h₀1
  have hj₀ : j₀ < r + 1 := Finset.mem_range.1 hj₀
  have ha₀ : a₀ < D := Finset.mem_range.1 ha₀
  have h₀2 : (Q j₀).coeff a₀ ≠ 0 := h₀2
  obtain ⟨S, hS⟩ : ∃ S, S = j₀ + D - a₀ := ⟨_, rfl⟩
  have hle : ∀ j a, j < r + 1 → a < D → (Q j).coeff a ≠ 0 → j + D - a ≤ S := fun j a h1 h2 h3 =>
    hS ▸ hmax (j, a) (Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_range.2 h1, Finset.mem_range.2 h2⟩, h3⟩)
  clear hmax h₀ h₀1 hI
  obtain ⟨d, hd⟩ : ∃ d, ∀ k, (lead r D S Q k).natDegree ≤ d := ⟨_, lead_deg⟩
  have main : ∀ k ∈ {k : ℕ | (k + 1).Prime ∧ d + S < k}, lead r D S Q k = 0 := by
    rintro k ⟨hp, hk⟩
    by_contra hA
    have h1 : (primitiveRoots (k + 1) ℂ).card ≤ (lead r D S Q k).natDegree := by
      refine le_trans (Finset.card_le_card (t := (lead r D S Q k).roots.toFinset) fun z hz => ?_)
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hA]
      exact lead_root hD hode hle (by omega) (by omega) ((mem_primitiveRoots (by omega)).1 hz)
    rw [Complex.card_primitiveRoots, Nat.totient_prime hp] at h1
    have := hd k
    omega
  -- compare coefficients
  obtain ⟨t, ht⟩ : ∃ t, ((Q j₀).coeff a₀).coeff t ≠ 0 := by
    by_contra h
    push Not at h
    exact h₀2 (Polynomial.leadingCoeff_eq_zero.1 (h _))
  have hind := fall_indep r (fun j => ∑ a ∈ Finset.range D,
    if j + D - a = S then ((Q j).coeff a).coeff t else 0) (primes_infinite (d + S)) (fun k hk => by
      rw [← lead_coeff, main k hk, Polynomial.coeff_zero]) j₀ (by omega)
  have hind : ∑ a ∈ Finset.range D, (if j₀ + D - a = S then ((Q j₀).coeff a).coeff t else 0) = 0 := hind
  rw [Finset.sum_eq_single a₀ (fun a ha hne => ite_eq_right fun h => hne (by
      have := Finset.mem_range.1 ha; omega)) (fun h => absurd (Finset.mem_range.2 ha₀) h),
    ite_eq_left hS.symm] at hind
  exact ht hind

end Gaps
