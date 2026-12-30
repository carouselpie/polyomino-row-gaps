import Gaps.Strength

/-!
# The pole of `L_k` at the primitive `(k+1)`-th roots of unity

`Lk_strength`: at a primitive `(k+1)`-th root of unity `z`, the series `(1 - x^(k+1))^3 · L_k` has
no pole, and its value is a product of nonzero factors. For `j < k`, `L_j` has no pole at `z`.
-/

namespace Gaps
open PowerSeries

/-- Solving the two layer equations. -/
theorem solve_id {a b b' c p q E E' : ℤ⟦X⟧}
    (ha : (1 - X) * a = X) (hb : (1 - X) ^ 2 * b = X) (hb' : (1 - X) ^ 2 * b' = X)
    (hc : (1 - X) ^ 3 * c = X * (1 + X))
    (h1 : p = E + (b * p + a * (q - p))) (h2 : q = E' + (c * p + b' * (q - p))) :
    (Dp : ℤ⟦X⟧) * p = E * ((1 - C 3 * X + X ^ 2) * (1 - X) ^ 2) + E' * (X * (1 - X) ^ 3) ∧
    ((1 - X) * (Dp : ℤ⟦X⟧)) * q = E * (C 2 * X ^ 2 * (1 - X) ^ 2) + E' * ((1 - C 2 * X) * (1 - X) ^ 3) := by
  have hD : (Dp : ℤ⟦X⟧) = 1 - 5 * X + 7 * X ^ 2 - 4 * X ^ 3 := by
    have : (Dp : ℤ⟦X⟧) = Polynomial.coeToPowerSeries.ringHom Dp := rfl
    rw [this, Dp]
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have c2 : (C 2 : ℤ⟦X⟧) = 2 := by simp
  have c3 : (C 3 : ℤ⟦X⟧) = 3 := by simp
  have i1 : (1 - 2 * X) * p - X * (1 - X) * q = (1 - X) ^ 2 * E := by
    linear_combination (1 - X) ^ 2 * h1 + p * hb + (q - p) * (1 - X) * ha
  have i2 : (1 - X) * (1 - 3 * X + X ^ 2) * q - 2 * X ^ 2 * p = (1 - X) ^ 3 * E' := by
    linear_combination (1 - X) ^ 3 * h2 + p * hc + (q - p) * (1 - X) * hb'
  rw [hD, c2, c3]
  constructor
  · linear_combination (1 - 3 * X + X ^ 2) * i1 + X * i2
  · linear_combination 2 * X ^ 2 * i1 + (1 - 2 * X) * i2

/-- The shapes allowed in the recursion. -/
def Good (β : List ℕ) : Prop := β ≠ [] ∧ NC β ∧ ∀ a ∈ β, 1 ≤ a

/-- The index sets as finite sets. -/
noncomputable def full1 (s : List ℕ → Prop) (k : ℕ) : Finset (I1 s k) := (Set.toFinite Set.univ).toFinset
noncomputable def rest (s : List ℕ → Prop) (k : ℕ) : Finset (I2 s k) :=
  (Set.toFinite {β : I2 s k | β.1 ≠ [1]}).toFinset
theorem mem_full1 {s : List ℕ → Prop} {k : ℕ} (β : I1 s k) : β ∈ full1 s k := by simp [full1]
theorem mem_rest {s : List ℕ → Prop} {k : ℕ} (β : I2 s k) : β ∈ rest s k ↔ β.1 ≠ [1] := by simp [rest]

/-- The part of a layer equation that does not contain `Top k`. -/
noncomputable def EE (s : List ℕ → Prop) (k : ℕ) (f : Finset Cell → ℤ) : ℤ⟦X⟧ :=
  ∑ β ∈ full1 s k, M β.1 f + ∑ β ∈ rest s k,
    (M β.1 (fun S => f S * botLen β.1 S) * Top0 (k - gp β.1)
      + M β.1 (fun S => f S * 1) * (Top1 (k - gp β.1) - Top0 (k - gp β.1)))

theorem gp_pos_of {β : List ℕ} (h : Good β) (h1 : β.getLast? = some 1) (h2 : β ≠ [1]) : 1 ≤ gp β := by
  by_contra h0
  have := (nc_length h.2.1 h.2.2).1
  apply h2
  cases β with
  | nil => simp at h1
  | cons a t =>
    have ht : t = [] := List.length_eq_zero_iff.1 (by rw [List.length_cons] at this; omega)
    subst ht
    have : a = 1 := by simpa using h1
    rw [this]

theorem layer {s : List ℕ → Prop} (hs : ∀ β l, β ≠ [] → (s (β ++ l) ↔ s β)) (h1 : s [1]) (k : ℕ)
    {f : Finset Cell → ℤ} (hf : ∀ S S', row S 0 = row S' 0 → f S = f S') :
    GF (fun S : Cls s k => S.1.card) (fun S => f S.1) = EE s k f +
      (M [1] (fun S => f S * botLen [1] S) * Top0 k + M [1] (fun S => f S * 1) * (Top1 k - Top0 k)) := by
  classical
  have := Fintype.ofFinite (I1 s k)
  have := Fintype.ofFinite (I2 s k)
  have e := cut_series hs k hf
  let β₀ : I2 s k := ⟨[1], ⟨by simp, trivial, by simp, by simp⟩, rfl, h1⟩
  have hβ₀ : k - gp β₀.1 = k := by simp [β₀]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β₀), hβ₀] at e
  have hf : rest s k = Finset.univ.erase β₀ := by
    ext β
    rw [mem_rest, Finset.mem_erase]
    simp only [Finset.mem_univ, and_true]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩
  have hf1 : full1 s k = Finset.univ := by ext β; simp [mem_full1]
  rw [e, EE, hf, hf1]; ring

variable {z : ℂ}

theorem ee_rg {s : List ℕ → Prop} {k : ℕ} {f : Finset Cell → ℤ}
    (hM : ∀ β, Good β → gp β ≤ k → Rg z (M β f) ∧ Rg z (M β fun S => f S * botLen β S))
    (hT : ∀ j < k, Rg z (Top0 j) ∧ Rg z (Top1 j)) : Rg z (EE s k f) := by
  classical
  refine (Rg.sum _ fun β _ => (hM β.1 ⟨β.2.1.1, β.2.1.2.1, β.2.1.2.2.1⟩ β.2.1.2.2.2).1).add
    (Rg.sum _ fun β hβ => ?_)
  have hg : Good β.1 := ⟨β.2.1.1, β.2.1.2.1, β.2.1.2.2.1⟩
  have h1 := gp_pos_of hg β.2.2.1 ((mem_rest β).1 hβ)
  have h2 := β.2.1.2.2.2
  obtain ⟨m1, m2⟩ := hM β.1 hg h2
  obtain ⟨t0, t1⟩ := hT (k - gp β.1) (by omega)
  exact (m2.mul t0).add (Rg.mul (by simpa using m1) (t1.sub t0))

open Classical in
theorem ee_v3 {s : List ℕ → Prop} {k : ℕ} {f : Finset Cell → ℤ} {t : ℂ} {w : List ℕ → ℂ}
    (hz : z ^ (k + 1) = 1) (hk : 1 ≤ k)
    (hM : ∀ β, Good β → gp β < k → Rg z (M β f) ∧ Rg z (M β fun S => f S * botLen β S))
    (hM' : ∀ β, Good β → gp β = k → V3 z (k + 1) (M β f) 0 ∧
      V3 z (k + 1) (M β fun S => f S * botLen β S) (w β))
    (hT : ∀ j < k, Rg z (Top0 j) ∧ Rg z (Top1 j)) (ht : Val z (Top0 0) t) :
    V3 z (k + 1) (EE s k f) (∑ β ∈ rest s k,
      if gp β.1 = k then w β.1 * t else 0) := by
  have h1 := V3.sum (z := z) (m := k + 1) (c := fun _ => 0)
    (full1 s k) (F := fun β => M β.1 f) fun β _ =>
      (hM' β.1 ⟨β.2.1.1, β.2.1.2.1, β.2.1.2.2.1⟩ β.2.2.1).1
  have h2 := V3.sum (z := z) (m := k + 1) (c := fun β => if gp β.1 = k then w β.1 * t else 0)
    (rest s k)
    (F := fun β => M β.1 (fun S => f S * botLen β.1 S) * Top0 (k - gp β.1)
      + M β.1 (fun S => f S * 1) * (Top1 (k - gp β.1) - Top0 (k - gp β.1))) fun β hβ => by
    have hg : Good β.1 := ⟨β.2.1.1, β.2.1.2.1, β.2.1.2.2.1⟩
    have h1 := gp_pos_of hg β.2.2.1 ((mem_rest β).1 hβ)
    have h2 := β.2.1.2.2.2
    have e : (fun S => f S * 1) = f := funext fun S => mul_one _
    simp only [e]
    by_cases h : gp β.1 = k
    · rw [ite_eq_left h, h, Nat.sub_self]
      obtain ⟨m1, m2⟩ := hM' β.1 hg h
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hT 0 (by omega)
      have := (m2.mulr ht).add (m1.mulr (hb.sub ha))
      rwa [zero_mul, add_zero] at this
    · rw [ite_eq_right h]
      obtain ⟨m1, m2⟩ := hM β.1 hg (by omega)
      obtain ⟨t0, t1⟩ := hT (k - gp β.1) (by omega)
      exact V3.of_rg hz ((m2.mul t0).add (m1.mul (t1.sub t0)))
  have := h1.add h2
  rwa [Finset.sum_const_zero, zero_add] at this

/-- The two equations for the shapes that begin with a single bar. -/
theorem top_id (k : ℕ) :
    (Dp : ℤ⟦X⟧) * Top0 k = EE One k (fun _ => 1) * ((1 - C 3 * X + X ^ 2) * (1 - X) ^ 2)
      + EE One k (fun S => (topLen S : ℤ)) * (X * (1 - X) ^ 3) ∧
    ((1 - X) * (Dp : ℤ⟦X⟧)) * Top1 k = EE One k (fun _ => 1) * (C 2 * X ^ 2 * (1 - X) ^ 2)
      + EE One k (fun S => (topLen S : ℤ)) * ((1 - C 2 * X) * (1 - X) ^ 3) := by
  obtain ⟨m0, m1, m2, m3⟩ := bar_moments
  have e1 := layer one_head rfl k (f := fun _ => 1) (fun _ _ _ => rfl)
  have e2 := layer one_head rfl k (f := fun S => (topLen S : ℤ)) (fun S S' h => by simp only [topLen, h])
  simp only [one_mul, mul_one] at e1 e2
  exact solve_id m0 m2 m1 m3 e1 e2

theorem Lk_id (k : ℕ) : Lk k = Top0 k + (EE (fun _ => True) k (fun _ => 1) - EE One k fun _ => 1) := by
  have e1 := layer one_head rfl k (f := fun _ => 1) (fun _ _ _ => rfl)
  have e2 := layer (s := fun _ => True) (fun _ _ _ => Iff.rfl) trivial k (f := fun _ => 1)
    (fun _ _ _ => rfl)
  change Lk k = _ at e2
  change Top0 k = _ at e1
  rw [e2]; linear_combination -e1

section
variable (hz1 : ‖z‖ = 1) (hz2 : z ≠ 1)
include hz1

omit hz1 in
theorem factors : Val z ((1 - C 3 * X + X ^ 2) * (1 - X) ^ 2 : ℤ⟦X⟧) ((1 - 3 * z + z ^ 2) * (1 - z) ^ 2) ∧
    Val z (X * (1 - X) ^ 3 : ℤ⟦X⟧) (z * (1 - z) ^ 3) ∧
    Val z (C 2 * X ^ 2 * (1 - X) ^ 2 : ℤ⟦X⟧) (2 * z ^ 2 * (1 - z) ^ 2) ∧
    Val z ((1 - C 2 * X) * (1 - X) ^ 3 : ℤ⟦X⟧) ((1 - 2 * z) * (1 - z) ^ 3) := by
  have c2 := Val.const (z := z) 2; have c3 := Val.const (z := z) 3
  push_cast at c2 c3
  have x := val_X z; have y := val_1X z
  exact ⟨((Val.one.sub (c3.mul x)).add (x.pow 2)).mul (y.pow 2), x.mul (y.pow 3),
    (c2.mul (x.pow 2)).mul (y.pow 2), (Val.one.sub (c2.mul x)).mul (y.pow 3)⟩

include hz2 in
/-- No pole as long as all shapes have few gaps. -/
theorem top_rg {k : ℕ} (hz : IsPrimitiveRoot z (k + 1)) : ∀ j < k, Rg z (Top0 j) ∧ Rg z (Top1 j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hT := fun i hi => ih i hi (by omega)
    have mom : ∀ β, Good β → gp β ≤ j → _ := fun β hg hb =>
      moments_rg hg.1 hg.2.2 hz (Or.inl (by omega))
    obtain ⟨a, ha⟩ := ee_rg (s := One) (f := fun _ => 1) (fun β hg hb => by
      have := mom β hg hb; exact ⟨this.1, by simpa using this.2.2.1⟩) hT
    obtain ⟨b, hb⟩ := ee_rg (s := One) (f := fun S => (topLen S : ℤ)) (fun β hg hb => by
      have := mom β hg hb; exact ⟨this.2.1, this.2.2.2⟩) hT
    obtain ⟨f1, f2, f3, f4⟩ := factors (z := z)
    obtain ⟨i1, i2⟩ := top_id j
    have hD := D_ne hz1
    have h1 := (ha.mul f1).add (hb.mul f2); rw [← i1] at h1
    have h2 := (ha.mul f3).add (hb.mul f4); rw [← i2] at h2
    exact ⟨(h1.div (val_D z) hD).rg, (h2.div ((val_1X z).mul (val_D z))
      (mul_ne_zero (sub_ne_zero.2 hz2.symm) hD)).rg⟩

include hz2 in
theorem Lk_rg {k : ℕ} (hz : IsPrimitiveRoot z (k + 1)) : ∀ j < k, Rg z (Lk j) := by
  intro j hj
  have hT := top_rg hz1 hz2 hz
  have h : ∀ s, Rg z (EE s j fun _ => 1) := fun s => ee_rg (fun β hg hb => by
    have := moments_rg hg.1 hg.2.2 hz (Or.inl (by omega)); exact ⟨this.1, by simpa using this.2.2.1⟩)
    fun i hi => hT i (by omega)
  rw [Lk_id]
  exact (hT j hj).1.add ((h _).sub (h _))

/-- The value of `T`. -/
noncomputable def tv (z : ℂ) : ℂ := z * (1 - z) ^ 3 / (1 - 5 * z + 7 * z ^ 2 - 4 * z ^ 3)

omit hz1 in
theorem ee_zero (f : Finset Cell → ℤ) : EE One 0 f = M [1] f := by
  classical
  have only : ∀ β : List ℕ, Good β → gp β = 0 → One β → β = [1] := fun β hg h0 h1 => by
    have := (nc_length hg.2.1 hg.2.2).1
    cases β with
    | nil => exact absurd rfl hg.1
    | cons a t =>
      have ht : t = [] := List.length_eq_zero_iff.1 (by rw [List.length_cons] at this; omega)
      subst ht
      have : a = 1 := by simpa [One] using h1
      rw [this]
  unfold EE
  rw [Finset.sum_eq_zero (s := rest One 0), add_zero]
  · let b : I1 One 0 := ⟨[1], ⟨by simp, trivial, by simp, by simp⟩, by simp, rfl⟩
    have hb : ∀ x : I1 One 0, x = b := fun x =>
      Subtype.ext (only x.1 ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2.1⟩ x.2.2.1 x.2.2.2)
    rw [Finset.sum_eq_single b (fun x _ h => absurd (hb x) h) fun h => absurd (mem_full1 b) h]
  · intro β hβ
    have := gp_pos_of ⟨β.2.1.1, β.2.1.2.1, β.2.1.2.2.1⟩ β.2.2.1 ((mem_rest β).1 hβ)
    have := β.2.1.2.2.2; omega

theorem top_zero : Val z (Top0 0) (tv z) := by
  have hD := D_ne hz1
  obtain ⟨i1, _⟩ := top_id 0
  rw [ee_zero, ee_zero] at i1
  obtain ⟨m0, m1, _, _⟩ := bar_moments
  have c3 : (C 3 : ℤ⟦X⟧) = 3 := by simp
  have e : (Dp : ℤ⟦X⟧) * Top0 0 = X * (1 - X) ^ 3 := by
    rw [i1, c3]
    linear_combination (1 - 3 * X + X ^ 2) * (1 - X) * m0 + X * (1 - X) * m1
  have h := (factors (z := z)).2.1
  rw [← e] at h
  exact h.div (val_D z) hD

include hz2 in
/-- **The pole of `L_k`.** -/
theorem Lk_strength {k : ℕ} (hk : 1 ≤ k) (hz : IsPrimitiveRoot z (k + 1)) :
    V3 z (k + 1) (Lk k)
      (tv z ^ 2 * (2 * z⁻¹ * (sig z 1 : ℂ) ^ k * Rk (sig z) (z ^ (-3 : ℤ)) k)) := by
  classical
  have hzm := hz.pow_eq_one
  have hT := top_rg hz1 hz2 hz
  have ht := top_zero hz1
  set val : List Bool → ℂ := fun ts => 2 * (z⁻¹ * (sig z 1 : ℂ) ^ k * rr z ts) with hval
  set vv : List ℕ → ℂ := fun β => ∑ ts ∈ TT k, if β = alt ts then val ts else 0 with hvv
  have low : ∀ β, Good β → gp β < k → _ := fun β hg hb =>
    moments_rg hg.1 hg.2.2 hz (Or.inl (by omega))
  have high : ∀ β, Good β → gp β = k → V3 z (k + 1) (M β fun _ => 1) 0 ∧
      V3 z (k + 1) (M β fun S => (topLen S : ℤ)) 0 ∧ V3 z (k + 1) (M β fun S => (botLen β S : ℤ)) 0 ∧
      V3 z (k + 1) (M β fun S => (topLen S : ℤ) * botLen β S) (vv β) := by
    intro β hg hb
    by_cases ha : Alt β
    · obtain ⟨ts, rfl⟩ := exists_alt _ β rfl ha
      rw [alt_gp] at hb
      have hv : vv (alt ts) = val ts := by
        rw [hvv]; simp only
        rw [Finset.sum_eq_single ts (fun t _ h => ite_eq_right fun e => h (alt_inj e).symm)
          fun h => absurd ((mem_TT k ts).2 hb) h, ite_eq_left rfl]
      rw [hv, hval]
      subst hb
      exact moments_alt ts hz hz1
    · have hv : vv β = 0 := by
        rw [hvv]
        exact Finset.sum_eq_zero fun ts _ => ite_eq_right fun e => ha (by rw [e]; exact alt_Alt ts)
      obtain ⟨a, b, c, d⟩ := moments_rg hg.1 hg.2.2 hz (Or.inr ⟨by omega, hg.2.1, ha⟩)
      rw [hv]
      exact ⟨V3.of_rg hzm a, V3.of_rg hzm b, V3.of_rg hzm c, V3.of_rg hzm d⟩
  have E1 := ee_v3 (s := One) (f := fun _ => 1) (w := fun _ => 0) hzm hk
    (fun β hg hb => by have := low β hg hb; exact ⟨this.1, by simpa using this.2.2.1⟩)
    (fun β hg hb => by have := high β hg hb; exact ⟨this.1, by simpa using this.2.2.1⟩) hT ht
  have ET := ee_v3 (s := fun _ => True) (f := fun _ => 1) (w := fun _ => 0) hzm hk
    (fun β hg hb => by have := low β hg hb; exact ⟨this.1, by simpa using this.2.2.1⟩)
    (fun β hg hb => by have := high β hg hb; exact ⟨this.1, by simpa using this.2.2.1⟩) hT ht
  simp only [zero_mul, ite_self, Finset.sum_const_zero] at E1 ET
  have E2 := ee_v3 (s := One) (f := fun S => (topLen S : ℤ)) (w := vv) hzm hk
    (fun β hg hb => by have := low β hg hb; exact ⟨this.2.1, this.2.2.2⟩)
    (fun β hg hb => by have := high β hg hb; exact ⟨this.2.1, this.2.2.2⟩) hT ht
  have hsum : (∑ β ∈ rest One k,
      if gp β.1 = k then vv β.1 * tv z else 0) = (∑ ts ∈ TT k, val ts) * tv z := by
    have e1 : ∀ β ∈ rest One k,
        (if gp β.1 = k then vv β.1 * tv z else 0) =
          ∑ ts ∈ TT k, if β.1 = alt ts then val ts * tv z else 0 := fun β _ => by
      have : ∑ ts ∈ TT k, (if β.1 = alt ts then val ts * tv z else 0) = vv β.1 * tv z := by
        rw [hvv]; simp only; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun ts _ => by split_ifs <;> simp
      rw [this]
      by_cases h : gp β.1 = k
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        have : vv β.1 = 0 := Finset.sum_eq_zero fun ts hts => ite_eq_right fun e => h (by
          rw [e, alt_gp]; exact (mem_TT k ts).1 hts)
        rw [this, zero_mul]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ts hts => ?_
    have hg := (mem_TT k ts).1 hts
    let b : I2 One k := ⟨alt ts, ⟨alt_ne ts, (alt_Alt ts).nc, alt_pos ts, by rw [alt_gp, hg]⟩,
      alt_last ts, alt_head ts⟩
    rw [Finset.sum_eq_single b (fun β _ h => ite_eq_right fun e => h (Subtype.ext e)) fun h => ?_,
      ite_eq_left rfl]
    exfalso; apply h
    refine (mem_rest b).2 fun h => ?_
    have := congrArg gp h
    simp only [b, alt_gp, hg] at this; simp at this; omega
  rw [hsum, hval, ← Finset.mul_sum, ← Finset.mul_sum, sum_rr] at E2
  obtain ⟨f1, f2, _, _⟩ := factors (z := z)
  have h1 := (E1.mulr f1).add (E2.mulr f2)
  rw [← (top_id k).1, zero_mul, zero_add] at h1
  have h2 : V3 z (k + 1) (Top0 k) _ := Val.div (g := (Dp : ℤ⟦X⟧)) (by
    have h1 : Val z _ _ := h1
    rwa [mul_left_comm] at h1) (val_D z) (D_ne hz1)
  have h3 := h2.add (ET.sub E1)
  rw [← Lk_id, sub_zero, add_zero] at h3
  convert h3 using 1
  unfold tv; ring

end
end Gaps
