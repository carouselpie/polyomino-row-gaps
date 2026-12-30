import Gaps.AltEval
import Gaps.Unit
import Gaps.Recursion

/-!
# The moments of a shape at a root of unity

`V3 z m f c`: the series `(1 - x^m)^3 · f` has no pole at `z` and the value `c` there. For a shape
`β` with `gp β + 1 = m`, the only moment with `c ≠ 0` is (first row)·(last row), for alternating `β`.
-/

namespace Gaps
open PowerSeries

def V3 (z : ℂ) (m : ℕ) (f : ℤ⟦X⟧) (c : ℂ) : Prop := Val z ((1 - X ^ m) ^ 3 * f) c

namespace V3
variable {z : ℂ} {m : ℕ} {f g : ℤ⟦X⟧} {c d : ℂ}
theorem add (h : V3 z m f c) (h' : V3 z m g d) : V3 z m (f + g) (c + d) := by
  have := Val.add h h'; rwa [← mul_add] at this
theorem sub (h : V3 z m f c) (h' : V3 z m g d) : V3 z m (f - g) (c - d) := by
  have := Val.sub h h'; rwa [← mul_sub] at this
theorem mulr (h : V3 z m f c) (h' : Val z g d) : V3 z m (f * g) (c * d) := by
  have := Val.mul h h'; rwa [mul_assoc] at this
theorem mull (h : V3 z m f c) (h' : Val z g d) : V3 z m (g * f) (d * c) := by
  rw [mul_comm g, mul_comm d]; exact h.mulr h'
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℤ⟦X⟧} {c : ι → ℂ} (h : ∀ i ∈ s, V3 z m (F i) (c i)) :
    V3 z m (∑ i ∈ s, F i) (∑ i ∈ s, c i) := by
  unfold V3; rw [Finset.mul_sum]; exact Val.sum s h
theorem of_rg (hz : z ^ m = 1) (h : Rg z f) : V3 z m f 0 := by
  have h0 : Val z (1 - X ^ m : ℤ⟦X⟧) 0 := by have := Val.one_sub (z := z) m; rwa [hz, sub_self] at this
  exact h.kill (by simpa using h0.pow 3)
end V3

variable {l : List ℕ} {z : ℂ} {m : ℕ}

theorem exists_o (hne : l ≠ []) (hp : ∀ a ∈ l, 1 ≤ a) : ∃ o : Bar l, IsO o :=
  ⟨⟨⟨0, List.length_pos_iff.2 hne⟩, ⟨0, hp _ (List.getElem_mem _)⟩⟩, rfl, rfl⟩

/-- Few gaps: no pole. -/
theorem M_rg (hne : l ≠ []) (hp : ∀ a ∈ l, 1 ≤ a) (hz : IsPrimitiveRoot z m) (h : gp l + 1 < m)
    {f : Finset Cell → ℤ} {g : (Co l → ℤ) → ℤ} (hfg : ∀ v, Valid v → f (toS v) = g v) (hg : Quad g) :
    Rg z (M l f) := by
  classical
  obtain ⟨o, ho⟩ := exists_o hne hp
  rw [M_eq_sum hne hp ho hfg]
  refine Rg.sum _ fun E hE => ?_
  by_cases hc : ConnB E
  · exact (Rg.const _).mul (ind_rg hne hp ho hz (Finset.mem_powerset.1 hE) hc (Or.inl h) hg)
  · rw [cE_eq_zero hc]; simpa using (Val.zero (z := z)).rg

/-- Not alternating: no pole. -/
theorem M_rg' (hne : l ≠ []) (hp : ∀ a ∈ l, 1 ≤ a) (hz : IsPrimitiveRoot z m) (h : gp l + 1 = m)
    (hn : NC l) (ha : ¬ Alt l)
    {f : Finset Cell → ℤ} {g : (Co l → ℤ) → ℤ} (hfg : ∀ v, Valid v → f (toS v) = g v) (hg : Quad g) :
    Rg z (M l f) := by
  classical
  obtain ⟨o, ho⟩ := exists_o hne hp
  rw [M_eq_sum hne hp ho hfg]
  refine Rg.sum _ fun E hE => ?_
  by_cases hc : ConnB E
  · exact (Rg.const _).mul (ind_rg hne hp ho hz (Finset.mem_powerset.1 hE) hc
      (Or.inr ⟨h, hn, fun h => ha h.1⟩) hg)
  · rw [cE_eq_zero hc]; simpa using (Val.zero (z := z)).rg

/-- Alternating shapes: the exact strength. `a` is the second difference of the weight. -/
theorem M_alt (ts : List Bool) (hz : IsPrimitiveRoot z (gs ts + 1)) (hz1 : ‖z‖ = 1)
    {f : Finset Cell → ℤ} {g : (Co (alt ts) → ℤ) → ℤ} (hfg : ∀ v, Valid v → f (toS v) = g v)
    (hg : Quad g) {a : ℤ} (h2 : ∀ (o : Bar (alt ts)) v,
      Dl (sh (o, false) (MF (alt ts))) (Dl (sh (o, false) (MF (alt ts))) g) v = a) :
    V3 z (gs ts + 1) (M (alt ts) f) (a * (z⁻¹ * (sig z 1 : ℂ) ^ gs ts * rr z ts)) := by
  classical
  have hne := alt_ne ts; have hp := alt_pos ts; have ha := alt_Alt ts; have hn := ha.nc
  have hm : gp (alt ts) + 1 = gs ts + 1 := by rw [alt_gp]
  have hstr : (str (MF (alt ts))).card = gs ts + 1 := by rw [str_MF ha, J_full ts _ le_rfl]
  have hzm : z ^ (gs ts + 1) = 1 := hz.pow_eq_one
  have h0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; exact zero_ne_one hz1
  obtain ⟨o, ho⟩ := exists_o hne hp
  -- the size of the base point
  set A : ℕ := (siz 0 ts).natAbs with hA
  have hpos : 0 ≤ siz A ts := by
    rw [siz_A]; push_cast
    have : (0 : ℤ) ≤ A * gs ts := by positivity
    have : -(A : ℤ) ≤ siz 0 ts := by omega
    nlinarith
  obtain ⟨n₀, hn₀⟩ := Int.eq_ofNat_of_zero_le hpos
  have hpow : z ^ n₀ = z ^ siz 0 ts := by
    rw [← zpow_natCast, ← hn₀, siz_A, zpow_add₀ h0, mul_comm (A : ℤ), zpow_mul, zpow_natCast,
      zpow_natCast, hzm, one_pow, mul_one]
  set c₁ : ℂ := z ^ siz 0 ts * (den z ts)⁻¹ with hc₁
  have hz0 : Val z (1 - X ^ (gs ts + 1) : ℤ⟦X⟧) 0 := by
    have := Val.one_sub (z := z) (gs ts + 1); rwa [hzm, sub_self] at this
  rw [M_eq_sum hne hp ho hfg]
  have key : ∀ E ∈ (pairs (alt ts)).powerset,
      V3 z (gs ts + 1) (C (cE E) * Sr sizeC (ind (Cs (alt ts) E) (o, false) g))
        ((if Outer E then cE E else 0 : ℤ) * (a * c₁)) := by
    intro E hE
    have hE := Finset.mem_powerset.1 hE
    by_cases hc : ConnB E
    · by_cases hO : Outer E
      · rw [ite_eq_left hO]
        have v1 := alt_value (A := A) hp ha ho hE hO hne hn hz hc hm hstr
          (fun x hx h => by
            obtain ⟨b1, b2⟩ := dd_bounds ts hx
            have := Nat.le_of_dvd b1 ((hz.pow_eq_one_iff_dvd _).1 h); omega)
          (n₀ := n₀) (by rw [size_pt, hn₀])
        rw [hpow, den_eq, div_eq_mul_inv, ← hc₁] at v1
        have v2 := second_diff hne hp ho hn hz hE hc hm (MF_up hp ha hE) hstr hg (h2 o)
        have v3 := (v2.kill hz0).add ((Val.const (z := z) a).mul v1)
        rw [zero_add] at v3
        refine V3.mull (g := C (cE E)) (?_ : Val z _ _) (Val.const _)
        have e : (1 - X ^ (gs ts + 1)) ^ 3 * Sr sizeC (ind (Cs (alt ts) E) (o, false) g) =
            (1 - X ^ (gs ts + 1)) * ((1 - X ^ (gs ts + 1)) ^ 2 * Sr sizeC (ind (Cs (alt ts) E) (o, false) g)
              - C a * Sr sizeC (ind (Cs (alt ts) E) (o, false) fun _ => 1))
            + C a * ((1 - X ^ (gs ts + 1)) * Sr sizeC (ind (Cs (alt ts) E) (o, false) fun _ => 1)) := by
          ring
        rw [e]; exact v3
      · rw [ite_eq_right hO, Int.cast_zero, zero_mul]
        exact V3.of_rg hzm ((Rg.const _).mul (ind_rg hne hp ho hz hE hc
          (Or.inr ⟨hm, hn, fun h => hO h.2⟩) hg))
    · have : (if Outer E then cE E else 0 : ℤ) = 0 := by rw [cE_eq_zero hc, ite_self]
      rw [this, cE_eq_zero hc, Int.cast_zero, zero_mul]
      refine V3.of_rg hzm ?_
      simpa using (Val.zero (z := z)).rg
  have := V3.sum _ key
  rw [← Finset.sum_mul, ← Int.cast_sum] at this
  have hgam : (∑ E ∈ (pairs (alt ts)).powerset, if Outer E then cE E else 0) = gam (alt ts) := rfl
  rw [hgam] at this
  have cf := closed_form hz1 ts
  have e1 : z ^ (-1 + (2 - 2 * (ts.length : ℤ)) * (gs ts + 1)) = z⁻¹ := by
    rw [zpow_add₀ h0, mul_comm (2 - 2 * (ts.length : ℤ)), zpow_mul]
    have : z ^ ((gs ts : ℤ) + 1) = 1 := by exact_mod_cast hzm
    rw [this, one_zpow, mul_one, zpow_neg_one]
  rw [e1] at cf
  have e2 : (gam (alt ts) : ℂ) * (a * c₁) = a * (z⁻¹ * (sig z 1 : ℂ) ^ gs ts * rr z ts) := by
    rw [← cf, hc₁]; ring
  rwa [e2] at this

/-! ### The four moments -/

theorem row_single (ha : Alt l) (o : Bar l) (i : Fin l.length) (h : i.1 % 2 = 0) :
    dRow i (sh (o, false) (MF l)) = 1 := by
  have h1 := (ha.2 _ i.2).1 h
  have p1 : ∀ (n : ℕ) (h : n = 1) (G : Fin n → ℤ), ∑ j, G j = G ⟨0, by omega⟩ := by
    rintro n rfl G; simp
  rw [dRow, p1 _ h1, sh, sh, if_congr (mem_MF ha _) rfl rfl, if_congr (mem_MF ha (⟨i, _⟩, false)) rfl rfl,
    (kS_single h _).1, (kS_single h _).1]
  simp

/-- The four weights as functions of the endpoints. -/
theorem weights (hne : l ≠ []) : ∃ i₀ i₁ : Fin l.length, i₀.1 = 0 ∧ i₁.1 = l.length - 1 ∧
    (∀ v : Co l → ℤ, Valid v → (topLen (toS v) : ℤ) = rowLen' i₀ v) ∧
    (∀ v : Co l → ℤ, Valid v → (botLen l (toS v) : ℤ) = rowLen' i₁ v) := by
  have h := List.length_pos_iff.2 hne
  refine ⟨⟨0, h⟩, ⟨l.length - 1, by omega⟩, rfl, rfl, fun v hv => ?_, fun v hv => ?_⟩
  · rw [← card_row_toS hv]; rfl
  · rw [← card_row_toS hv]; rfl

theorem moments_rg (hne : l ≠ []) (hp : ∀ a ∈ l, 1 ≤ a) (hz : IsPrimitiveRoot z m)
    (h : gp l + 1 < m ∨ gp l + 1 = m ∧ NC l ∧ ¬ Alt l) :
    Rg z (M l fun _ => 1) ∧ Rg z (M l fun S => (topLen S : ℤ)) ∧
      Rg z (M l fun S => (botLen l S : ℤ)) ∧ Rg z (M l fun S => (topLen S : ℤ) * botLen l S) := by
  obtain ⟨i₀, i₁, _, _, h0, h1⟩ := weights hne
  have key : ∀ {f : Finset Cell → ℤ} {g : (Co l → ℤ) → ℤ}, (∀ v, Valid v → f (toS v) = g v) →
      Quad g → Rg z (M l f) := fun hfg hg => by
    rcases h with h | ⟨h, hn, ha⟩
    · exact M_rg hne hp hz h hfg hg
    · exact M_rg' hne hp hz h hn ha hfg hg
  exact ⟨key (fun _ _ => rfl) quad_one, key h0 (quad_row i₀), key h1 (quad_row i₁),
    key (fun v hv => by rw [h0 v hv, h1 v hv]) (quad_mul i₀ i₁)⟩

theorem moments_alt (ts : List Bool) (hz : IsPrimitiveRoot z (gs ts + 1)) (hz1 : ‖z‖ = 1) :
    V3 z (gs ts + 1) (M (alt ts) fun _ => 1) 0 ∧
    V3 z (gs ts + 1) (M (alt ts) fun S => (topLen S : ℤ)) 0 ∧
    V3 z (gs ts + 1) (M (alt ts) fun S => (botLen (alt ts) S : ℤ)) 0 ∧
    V3 z (gs ts + 1) (M (alt ts) fun S => (topLen S : ℤ) * botLen (alt ts) S)
      (2 * (z⁻¹ * (sig z 1 : ℂ) ^ gs ts * rr z ts)) := by
  have ha := alt_Alt ts
  obtain ⟨i₀, i₁, e0, e1, h0, h1⟩ := weights (alt_ne ts)
  have r0 := fun o => row_single ha o i₀ (by omega)
  have r1 := fun o => row_single ha o i₁ (by have := ha.1; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using M_alt ts hz hz1 (g := fun _ => 1) (a := 0) (fun _ _ => rfl) quad_one
      fun o v => by simp [Dl]
  · simpa using M_alt ts hz hz1 (a := 0) h0 (quad_row i₀)
      fun o v => by simp only [Dl, rowLen_sub]; ring
  · simpa using M_alt ts hz hz1 (a := 0) h1 (quad_row i₁)
      fun o v => by simp only [Dl, rowLen_sub]; ring
  · have := M_alt ts hz hz1 (f := fun S => (topLen S : ℤ) * botLen (alt ts) S) (a := 2)
      (fun v hv => by rw [h0 v hv, h1 v hv]) (quad_mul i₀ i₁)
      fun o v => by simp only [Dl, rowLen_sub, r0, r1]; ring
    exact_mod_cast this

end Gaps
