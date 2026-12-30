import Gaps.Assembly

/-!
# Proposition B: one factor `D` per layer

The product formula gives two linear equations for the series `Top0 k`, `Top1 k`. Solving them
divides by `D` once, and everything else has only root-of-unity poles.
-/

namespace Gaps
open PowerSeries

/-! ### The single bar -/

theorem bar_shape (n : ℕ) :
    Shape ((Finset.Ico (0 : ℤ) (0 + (n + 1 : ℕ))).image fun c => ((0 : ℤ), c)) [1] := by
  have hm : ∀ x : Cell, x ∈ ((Finset.Ico (0 : ℤ) (0 + (n + 1 : ℕ))).image fun c => ((0 : ℤ), c)) ↔
      x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 < 0 + (n + 1 : ℕ) := by
    rintro ⟨r, c⟩
    simp only [Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨d, h, rfl, rfl⟩; exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩; exact ⟨c, h, rfl, rfl⟩
  refine ⟨by simp, by simp, fun x hx => ?_, fun i hi => ?_, ?_, (hm _).2 (by simp),
    fun c hc => ((hm _).1 hc).2.1⟩
  · have := (hm x).1 hx; simp; omega
  · have hi : i = 0 := by simpa using hi
    subst hi
    simp only [nb, List.getElem_cons_zero]
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext c
    have hr : ∀ c, c ∈ row ((Finset.Ico (0 : ℤ) (0 + (n + 1 : ℕ))).image fun c => ((0 : ℤ), c))
        ((0 : ℕ) : ℤ) ↔ 0 ≤ c ∧ c < 0 + (n + 1 : ℕ) := fun c => by rw [mem_row, hm]; simp
    simp only [Finset.mem_filter, hr, Finset.mem_singleton]
    push_cast; omega
  · rintro ⟨r, c⟩ hx ⟨r', d⟩ hy
    obtain ⟨h1, hx'⟩ := (hm _).1 hx; obtain ⟨h2, hy'⟩ := (hm _).1 hy
    simp only at h1 h2; subst h1; subst h2
    exact bar_conn (fun e h1 h2 => (hm _).2 ⟨rfl, h1, h2⟩) hx' hy'

/-- Single bars are counted by their length. -/
noncomputable def barEquiv : ℕ ≃ {S : Finset Cell // Shape S [1]} :=
  Equiv.ofBijective (fun n => ⟨_, bar_shape n⟩) (by
    have hc : ∀ n : ℕ, ((Finset.Ico (0 : ℤ) (0 + (n + 1 : ℕ))).image
        fun c => ((0 : ℤ), c)).card = n + 1 := fun n => by
      rw [Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, Int.card_Ico]; omega
    constructor
    · intro a b h
      have := congrArg (fun S => S.1.card) h
      simp only [hc] at this; omega
    · rintro ⟨S, hS⟩
      obtain ⟨h1, h2⟩ := hS.top rfl
      refine ⟨(row S 0).card - 1, Subtype.ext ?_⟩
      ext ⟨r, c⟩
      simp only [Finset.mem_image, Prod.mk.injEq]
      rw [show (row S 0).card - 1 + 1 = (row S 0).card by omega, zero_add, ← h2]
      constructor
      · rintro ⟨d, h, rfl, rfl⟩; exact mem_row.1 h
      · intro h
        have h3 := hS.rows _ h
        simp only [List.length_singleton, Nat.cast_one] at h3
        have : r = 0 := by omega
        subst this
        exact ⟨c, mem_row.2 h, rfl, rfl⟩)

theorem barEquiv_card (n : ℕ) : (barEquiv n).1.card = n + 1 ∧ topLen (barEquiv n).1 = n + 1 ∧
    botLen [1] (barEquiv n).1 = n + 1 := by
  have h1 : (barEquiv n).1.card = n + 1 := by
    change ((Finset.Ico (0 : ℤ) (0 + (n + 1 : ℕ))).image fun c => ((0 : ℤ), c)).card = _
    rw [Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, Int.card_Ico]; omega
  have h2 : topLen (barEquiv n).1 = n + 1 := by
    rw [← h1, topLen, row, Finset.card_image_of_injOn]
    · congr 1
      refine Finset.filter_true_of_mem fun x hx => ?_
      have := (barEquiv n).2.rows x hx
      simp at this; omega
    · intro x hx y hy h
      have := (Finset.mem_filter.1 hx).2; have := (Finset.mem_filter.1 hy).2
      exact Prod.ext (by omega) h
  exact ⟨h1, h2, h2⟩

theorem M_bar (f : Finset Cell → ℤ) (g : ℕ → ℤ) (h : ∀ n, f (barEquiv n).1 = g n) :
    M [1] f = X ^ 1 * mk g := by
  have hs : Graded fun n : ℕ => n + 1 := fun m =>
    (Set.finite_le_nat m).subset fun n (hn : n + 1 = m) => by simp only [Set.mem_ofPred_eq]; omega
  rw [M, ← GF_equiv hs barEquiv (fun n => (barEquiv_card n).1) (f := g) h]
  ext m
  rw [coeff_GF, coeff_X_pow_mul']
  split_ifs with hm
  · have : fib (fun n : ℕ => n + 1) m = {m - 1} := by
      ext n; rw [mem_fib hs, Finset.mem_singleton]; omega
    rw [this, Finset.sum_singleton, coeff_mk]
  · refine Finset.sum_eq_zero fun n hn => ?_
    rw [mem_fib hs] at hn; omega

/-- The three moments of a single bar, in the form `(1 - x)^i · M = …`. -/
theorem bar_moments :
    (1 - X) * M [1] (fun _ => 1) = (X : ℤ⟦X⟧) ∧
    (1 - X) ^ 2 * M [1] (fun S => (topLen S : ℤ)) = (X : ℤ⟦X⟧) ∧
    (1 - X) ^ 2 * M [1] (fun S => (botLen [1] S : ℤ)) = (X : ℤ⟦X⟧) ∧
    (1 - X) ^ 3 * M [1] (fun S => (topLen S : ℤ) * botLen [1] S) = (X * (1 + X) : ℤ⟦X⟧) := by
  set g : ℤ⟦X⟧ := mk 1 with hgdef
  have hg : g * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ
  have h0 : mk (fun _ => (1 : ℤ)) = g := rfl
  have h1 : mk (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) = g ^ 2 := by
    rw [hgdef, mk_one_pow_eq_mk_choose_add]
    ext n; simp [add_comm]
  have h2 : mk (fun n : ℕ => ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ)) = 2 * g ^ 3 - g ^ 2 := by
    have e : (2 : ℤ⟦X⟧) = C 2 := by simp
    rw [← h1, hgdef, mk_one_pow_eq_mk_choose_add, e]
    ext n
    simp only [coeff_mk, map_sub, coeff_C_mul]
    have : ((2 + n).choose 2) * 2 = (n + 2) * (n + 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
      rw [show 2 + n - 1 = n + 1 by omega, add_comm 2 n]
    have := congrArg (fun m : ℕ => (m : ℤ)) this
    push_cast at this ⊢; linarith
  rw [M_bar (fun _ => 1) (fun _ => 1) (fun _ => rfl),
    M_bar (fun S => (topLen S : ℤ)) (fun n => ((n + 1 : ℕ) : ℤ))
      (fun n => by rw [(barEquiv_card n).2.1]),
    M_bar (fun S => (botLen [1] S : ℤ)) (fun n => ((n + 1 : ℕ) : ℤ))
      (fun n => by rw [(barEquiv_card n).2.2]),
    M_bar (fun S => (topLen S : ℤ) * botLen [1] S) (fun n => ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ))
      (fun n => by rw [(barEquiv_card n).2.1, (barEquiv_card n).2.2]), h0, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination X * hg
  · linear_combination X * (g * (1 - X) + 1) * hg
  · linear_combination X * (g * (1 - X) + 1) * hg
  · linear_combination (2 * X * ((g * (1 - X)) ^ 2 + g * (1 - X) + 1)
      - X * (1 - X) * (g * (1 - X) + 1)) * hg

/-! ### Exactly one `D` per layer -/

/-- Solving the two equations for the series that start with a single bar. -/
theorem solve {R N : ℕ} (hR : 1 ≤ R) {a b b' c p q E E' : ℤ⟦X⟧}
    (ha : (1 - X) * a = X) (hb : (1 - X) ^ 2 * b = X) (hb' : (1 - X) ^ 2 * b' = X)
    (hc : (1 - X) ^ 3 * c = X * (1 + X)) (hE : Adm R N E) (hE' : Adm R N E')
    (h1 : p = E + (b * p + a * (q - p))) (h2 : q = E' + (c * p + b' * (q - p))) :
    Adm R (N + 1) p ∧ Adm R (N + 1) q := by
  have hD : (Dp : ℤ⟦X⟧) = 1 - 5 * X + 7 * X ^ 2 - 4 * X ^ 3 := by
    have : (Dp : ℤ⟦X⟧) = Polynomial.coeToPowerSeries.ringHom Dp := rfl
    rw [this, Dp]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have i1 : (1 - 2 * X) * p - X * (1 - X) * q = (1 - X) ^ 2 * E := by
    linear_combination (1 - X) ^ 2 * h1 + p * hb + (q - p) * (1 - X) * ha
  have i2 : (1 - X) * (1 - 3 * X + X ^ 2) * q - 2 * X ^ 2 * p = (1 - X) ^ 3 * E' := by
    linear_combination (1 - X) ^ 3 * h2 + p * hc + (q - p) * (1 - X) * hb'
  have pol : ∀ p : Polynomial ℤ, Adm R 0 (p : ℤ⟦X⟧) := fun p => Adm.of_poly p
  have x1 : Adm R 0 (X : ℤ⟦X⟧) := by simpa using Adm.X_pow (R := R) (N := 0) 1
  have y1 : Adm R 0 (1 - X : ℤ⟦X⟧) := Adm.one.sub x1
  have pow : ∀ {f : ℤ⟦X⟧} (n : ℕ), Adm R 0 f → Adm R 0 (f ^ n) := by
    intro f n hf
    induction n with
    | zero => simpa using Adm.one
    | succ n ih => rw [pow_succ]; exact ih.mul0 hf
  have two : Adm R 0 (2 : ℤ⟦X⟧) := by simpa using Adm.C (R := R) (N := 0) 2
  have three : Adm R 0 (3 : ℤ⟦X⟧) := by simpa using Adm.C (R := R) (N := 0) 3
  have quad : Adm R 0 (1 - 3 * X + X ^ 2 : ℤ⟦X⟧) :=
    (Adm.one.sub (three.mul0 x1)).add (pow 2 x1)
  constructor
  · apply Adm.of_D
    have : (Dp : ℤ⟦X⟧) * p = E * ((1 - 3 * X + X ^ 2) * (1 - X) ^ 2) + E' * (X * (1 - X) ^ 3) := by
      rw [hD]; linear_combination (1 - 3 * X + X ^ 2) * i1 + X * i2
    rw [this]
    exact (hE.mul0 (quad.mul0 (pow 2 y1))).add (hE'.mul0 (x1.mul0 (pow 3 y1)))
  · apply Adm.of_D
    apply Adm.of_loop (le_refl 1) hR
    have : (1 - X ^ 1) * ((Dp : ℤ⟦X⟧) * q)
        = E * (2 * X ^ 2 * (1 - X) ^ 2) + E' * ((1 - 2 * X) * (1 - X) ^ 3) := by
      rw [hD]; linear_combination 2 * X ^ 2 * i1 + (1 - 2 * X) * i2
    rw [this]
    exact (hE.mul0 ((two.mul0 (pow 2 x1)).mul0 (pow 2 y1))).add
      (hE'.mul0 ((Adm.one.sub (two.mul0 x1)).mul0 (pow 3 y1)))

theorem one_head (β l : List ℕ) (h : β ≠ []) : One (β ++ l) ↔ One β := by
  cases β with
  | nil => exact absurd rfl h
  | cons a β => simp [One]

/-- All four moments of a segment with at most `K` gaps. -/
theorem M_adm {β : List ℕ} {K : ℕ}
    (h : β ≠ [] ∧ NC β ∧ (∀ a ∈ β, 1 ≤ a) ∧ gp β ≤ K) :
    Adm (2 * K + 1) 0 (M β fun _ => 1) ∧ Adm (2 * K + 1) 0 (M β fun S => (topLen S : ℤ)) ∧
    Adm (2 * K + 1) 0 (M β fun S => (botLen β S : ℤ)) ∧
    Adm (2 * K + 1) 0 (M β fun S => (topLen S : ℤ) * botLen β S) := by
  have hl : β.length ≤ 2 * K + 1 := by have := (nc_length h.2.1 h.2.2.1).1; have := h.2.2.2; omega
  obtain ⟨h1, h2, h3, h4⟩ := shape_moments h.1 h.2.2.1
  exact ⟨h1.mono_R hl, h2.mono_R hl, h3.mono_R hl, h4.mono_R hl⟩

/-- Each layer costs exactly one more factor `D`. -/
theorem PQ_adm (K : ℕ) : ∀ k ≤ K, Adm (2 * K + 1) (k + 1) (Top0 k) ∧ Adm (2 * K + 1) (k + 1) (Top1 k) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  have := Fintype.ofFinite (I1 One k)
  have := Fintype.ofFinite (I2 One k)
  have e1 := cut_series one_head k (f := fun _ => 1) (fun _ _ _ => rfl)
  have e2 := cut_series one_head k (f := fun S => (topLen S : ℤ))
    (fun S S' h => by simp only [topLen, h])
  simp only [one_mul, mul_one] at e1 e2
  let β₀ : I2 One k := ⟨[1], ⟨by simp, trivial, by simp, by simp⟩, rfl, rfl⟩
  have hβ₀ : k - gp β₀.1 = k := by simp [β₀]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β₀), hβ₀] at e1 e2
  have low : ∀ β ∈ Finset.univ.erase β₀, k - gp β.1 < k := by
    intro β hβ
    have hne := (Finset.mem_erase.1 hβ).1
    have hg : gp β.1 ≠ 0 := by
      intro h0
      apply hne
      obtain ⟨β, ⟨h1, h2, h3, h4⟩, h5, h6⟩ := β
      have := (nc_length h2 h3).1
      simp only at h0
      rw [h0] at this
      cases β with
      | nil => exact absurd rfl h1
      | cons a t =>
        have ht : t = [] := List.length_eq_zero_iff.1 (by rw [List.length_cons] at this; omega)
        subst ht
        have : a = 1 := by simpa [One] using h6
        subst this; rfl
    have := β.2.1.2.2.2
    omega
  have mon : ∀ {β : List ℕ}, (β ≠ [] ∧ NC β ∧ (∀ a ∈ β, 1 ≤ a) ∧ gp β ≤ k) →
      (β ≠ [] ∧ NC β ∧ (∀ a ∈ β, 1 ≤ a) ∧ gp β ≤ K) :=
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans hk⟩
  have comb : ∀ β ∈ Finset.univ.erase β₀, ∀ m n : ℤ⟦X⟧, Adm (2 * K + 1) 0 m →
      Adm (2 * K + 1) 0 n → Adm (2 * K + 1) k
        (m * Top0 (k - gp β.1) + n * (Top1 (k - gp β.1) - Top0 (k - gp β.1))) := by
    intro β hβ m n hm hn
    have hlt := low β hβ
    obtain ⟨hp, hq⟩ := ih _ hlt (by omega)
    have hp := hp.mono (show _ ≤ k by omega); have hq := hq.mono (show _ ≤ k by omega)
    rw [mul_comm m, mul_comm n]
    exact (hp.mul0 hm).add ((hq.sub hp).mul0 hn)
  obtain ⟨m0, m1, m2, m3⟩ := bar_moments
  refine solve (by omega) (N := k)
    (E := ∑ β : I1 One k, M β.1 (fun _ => 1) + ∑ β ∈ Finset.univ.erase β₀,
      (M β.1 (fun S => (botLen β.1 S : ℤ)) * Top0 (k - gp β.1)
        + M β.1 (fun _ => 1) * (Top1 (k - gp β.1) - Top0 (k - gp β.1))))
    (E' := ∑ β : I1 One k, M β.1 (fun S => (topLen S : ℤ)) + ∑ β ∈ Finset.univ.erase β₀,
      (M β.1 (fun S => (topLen S : ℤ) * botLen β.1 S) * Top0 (k - gp β.1)
        + M β.1 (fun S => (topLen S : ℤ)) * (Top1 (k - gp β.1) - Top0 (k - gp β.1))))
    m0 m2 m1 m3 ?_ ?_ ?_ ?_
  · refine (Adm.sum _ _ fun β _ => ((M_adm (mon β.2.1)).1).mono (Nat.zero_le _)).add
      (Adm.sum _ _ fun β hβ => comb β hβ _ _ (M_adm (mon β.2.1)).2.2.1 (M_adm (mon β.2.1)).1)
  · refine (Adm.sum _ _ fun β _ => ((M_adm (mon β.2.1)).2.1).mono (Nat.zero_le _)).add
      (Adm.sum _ _ fun β hβ => comb β hβ _ _ (M_adm (mon β.2.1)).2.2.2 (M_adm (mon β.2.1)).2.1)
  · refine Eq.trans e1 ?_; ring
  · refine Eq.trans e2 ?_; ring

/-- Anchored polyominoes with exactly `k` gaps. -/
noncomputable def Lk (k : ℕ) : ℤ⟦X⟧ := GF (fun S : Cls (fun _ => True) k => S.1.card) fun _ => 1

/-- **Proposition B / Theorem 2 (a), (b).** -/
theorem Lk_adm (k : ℕ) : Adm (2 * k + 1) (k + 1) (Lk k) := by
  classical
  have := Fintype.ofFinite (I1 (fun _ => True) k)
  have := Fintype.ofFinite (I2 (fun _ => True) k)
  have e := cut_series (s := fun _ => True) (fun _ _ _ => Iff.rfl) k (f := fun _ => 1)
    (fun _ _ _ => rfl)
  simp only [one_mul, mul_one] at e
  rw [Lk, e]
  refine (Adm.sum _ _ fun β _ => ((M_adm β.2.1).1).mono (Nat.zero_le _)).add
    (Adm.sum _ _ fun β _ => ?_)
  obtain ⟨hp, hq⟩ := PQ_adm k (k - gp β.1) (by omega)
  have hp := hp.mono (show _ ≤ k + 1 by omega); have hq := hq.mono (show _ ≤ k + 1 by omega)
  rw [mul_comm (M β.1 _) (Top0 _), mul_comm (M β.1 _) (Top1 _ - Top0 _)]
  exact (hp.mul0 (M_adm β.2.1).2.2.1).add ((hq.sub hp).mul0 (M_adm β.2.1).1)

end Gaps
