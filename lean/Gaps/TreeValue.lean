import Gaps.TreeFar

/-!
# The strength of the pole of an alternating shape

Taking first differences along all tree shifts turns the indicator of the system into the indicator
of a single ray, up to a function that vanishes far along the main cut. This gives the exact value
of `(1 - x^m) · (series of the system)` at a primitive `m`-th root of unity (`alt_value`).
-/

namespace Gaps
open PowerSeries
variable {l : List ℕ} {E : Finset (Bar l × Bar l)}

/-- The coordinates that are not in row `0`. -/
def nr (l : List ℕ) : Finset (Co l) := Finset.univ.filter fun x => x.1.1.1 ≠ 0
theorem mem_nr (x : Co l) : x ∈ nr l ↔ x.1.1.1 ≠ 0 := by simp [nr]

/-- The slack and the sign that the difference of the condition picks out. -/
def tt (k : ℕ) : ℤ := if k = 0 ∨ k = 3 then 1 else 0
def sg (k : ℕ) : ℤ := if k = 0 ∨ k = 3 then -1 else 1

theorem cond_diff {k : ℕ} (hk : k ≤ 3) (z : ℤ) :
    ((if cond k z then 1 else 0) - if cond k (z - if k ≤ 1 then 1 else -1) then 1 else 0 : ℤ) =
      sg k * if z = tt k then 1 else 0 := by
  unfold cond sg tt
  interval_cases k <;> simp <;> split_ifs <;> omega

/-- The base point: the depth of a coordinate, and the point with prescribed slacks. -/
def dep (x : Co l) : ℤ := (x.1.1.1 / 2 : ℕ) + if kd x = 3 then 1 else 0
def pt (A : ℤ) (x : Co l) : ℤ := if S x = true then A - dep x else dep x

section
variable (hp : ∀ a ∈ l, 1 ≤ a) (ha : Alt l)

include ha in
theorem L_pt (A : ℤ) {x : Co l} (hx : x.1.1.1 ≠ 0) : L hp x (pt A) = tt (kd x) := by
  have h1 : dep x - dep (par hp x) = tt (kd x) := by
    have hk := par_kd hp ha x
    unfold dep
    rw [ite_eq_right (show ¬ kd (par hp x) = 3 by omega), par_row, rp, tt]
    rcases cls4 ha x with ⟨h, _, _, _, hk⟩ | ⟨h, _, _, _, _, hk⟩ | ⟨h, _, _, _, _, hk⟩ | ⟨h, _, _, _, hk⟩
    · simp only [hk]; simp; omega
    · cases hb : x.2 <;> simp only [hb] at hk <;> simp at hk <;> simp only [hk] <;> simp
      omega
    · cases hb : x.2 <;> simp only [hb] at hk <;> simp at hk <;> simp only [hk] <;> simp
      omega
    · simp only [hk]; simp
  unfold L pt
  rw [par_S hp ha]
  by_cases hs : S x = true
  · simp only [ite_eq_left hs]; linarith
  · simp only [ite_eq_right hs]; linarith

variable {o : Bar l} (ho : IsO o)

include hp ha ho in
/-- A point with the slacks of the base point lies on the line through the base point. -/
theorem eq_line {A : ℤ} {v : Co l → ℤ} (h0 : v (o, false) = 0)
    (h : ∀ x : Co l, x.1.1.1 ≠ 0 → L hp x v = tt (kd x)) :
    v = pt A + (v (o, true) - A) • sh (o, false) (MF l) := by
  have ho2 : o.1.1 % 2 = 0 := by rw [ho.1]
  have sf := (kS_single ho2 false).1; have st := (kS_single ho2 true).1
  have dep0 : ∀ x : Co l, x.1.1.1 = 0 → dep x = 0 := fun x hx => by
    have : kd x = 0 := by simp [kd, hx]
    simp [dep, hx, this]
  have root : ∀ x : Co l, x.1.1.1 = 0 → x = (o, S x) := fun x hx => by
    obtain ⟨h1, h2⟩ := root_eq ha hx
    exact co_ext (hx.trans ho.1.symm) (h2.trans ho.2.symm)
      (by rw [show x.2 = S x from by have := (kS_single (B := x.1) (by omega) x.2).1; exact this.symm])
  funext x
  rw [slack_det hp ha (v := v) (w := pt A) (a := 0) (b := v (o, true) - A)
    (fun x hx => by rw [h x hx, L_pt hp ha A hx]) (fun x hx => ?_) x]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sh, mem_MF ha, sf]
    by_cases hs : S x = true <;> simp [hs]
  · have hr := root x hx
    unfold pt; rw [dep0 x hx]
    by_cases hs : S x = true
    · rw [ite_eq_left hs, ite_eq_left hs]; rw [hs] at hr; rw [hr]; ring
    · rw [ite_eq_right hs, ite_eq_right hs]
      have hs : S x = false := by simpa using hs
      rw [hs] at hr; rw [hr, h0]; ring

/-- Products over all coordinates outside row `0`, bar by bar. -/
theorem prod_nr {R : Type*} [CommMonoid R] (f : Co l → R) :
    ∏ x ∈ nr l, f x = ∏ B : Bar l, if B.1.1 = 0 then 1 else f (B, true) * f (B, false) := by
  rw [nr, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun B _ => ?_
  rw [Fintype.prod_bool]
  by_cases h : B.1.1 = 0 <;> simp [h]

theorem prod_sg : ∏ x ∈ nr l, sg (kd x) = 1 := by
  rw [prod_nr]
  refine Finset.prod_eq_one fun B _ => ?_
  split_ifs with h
  · rfl
  rcases Nat.mod_two_eq_zero_or_one B.1.1 with he | he
  · rw [(kS_single he true).2, (kS_single he false).2]; decide
  by_cases h1 : IsFst B
  · rw [(kS_fst he h1 true).2, (kS_fst he h1 false).2]; decide
  by_cases h2 : IsLst B
  · rw [(kS_lst he h1 h2 true).2, (kS_lst he h1 h2 false).2]; decide
  · rw [(kS_mid he h1 h2 true).2, (kS_mid he h1 h2 false).2]; decide

theorem rho_o (x : Co l) : rho o x (o, false) = 0 := sh_o _

include hp ha ho in
/-- Far along the main cut, the differences of the indicator are the indicator of a ray. -/
theorem dls_far (hE : E ⊆ pairs l) (hO : Outer E) (_hne : l ≠ []) (A : ℤ) : ∃ G : ℕ, ∀ v,
    Sep (Cs l E) G (MF l) v →
      dls (rho o) (nr l).toList (ind (Cs l E) (o, false) fun _ => 1) v
        = ray (pt A) (sh (o, false) (MF l)) v := by
  classical
  obtain ⟨G, hG⟩ := far_iff hp ha hE hO (o, false)
  have hle : ∀ e ∈ (nr l).toList, ∀ u, |rho o e u| ≤ 1 := fun e _ u => sh_le _ u
  refine ⟨max (G + 2 * (nr l).toList.length) (A.natAbs), fun v hs => ?_⟩
  rw [dls_congr (nr l).toList hle (G := G) (ψ := fun v => (if v (o, false) = 0 then 1 else 0) *
    ∏ x ∈ nr l, (fun z : ℤ => if cond (kd x) z then (1 : ℤ) else 0) (L hp x v)) (fun v hv => ?_) v
    (hs.mono (le_max_left _ _))]
  · rw [dls_prod (L := fun x => L hp x) (h := fun x z => if cond (kd x) z then (1 : ℤ) else 0)
      (η := eta) (c := fun v => if v (o, false) = 0 then 1 else 0) (nr l) (nr l).toList
      (Finset.nodup_toList _) (fun e he => Finset.mem_toList.1 he)
      (fun e _ v => by simp only [Pi.sub_apply, rho_o, sub_zero])
      (fun e he v => L_self hp ha o ((mem_nr e).1 (Finset.mem_toList.1 he)) v)
      (fun e _ e' he' hne v => L_other hp ha o ((mem_nr e').1 he') hne v)]
    have e1 : ∀ x ∈ nr l, (if x ∈ (nr l).toList then ((if cond (kd x) (L hp x v) then 1 else 0)
        - if cond (kd x) (L hp x v - eta x) then 1 else 0 : ℤ) else
          if cond (kd x) (L hp x v) then 1 else 0) =
        sg (kd x) * if L hp x v = tt (kd x) then 1 else 0 := fun x hx => by
      rw [ite_eq_left (Finset.mem_toList.2 hx), eta, cond_diff (kd_le x)]
    rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, prod_sg, one_mul]
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    by_cases h0 : v (o, false) = 0
    · rw [ite_eq_left h0, one_mul]
      by_cases h : ∀ x ∈ nr l, L hp x v = tt (kd x)
      · rw [ite_eq_left h, ray, ite_eq_left]
        have hl := eq_line hp ha ho (A := A) h0 fun x hx => h x ((mem_nr x).2 hx)
        have ho2 : o.1.1 % 2 = 0 := by rw [ho.1]
        have := hs (o, true) ((mem_MF ha _).2 (kS_single ho2 true).1) (o, false) (fun h => by
          rw [mem_MF ha, (kS_single ho2 false).1] at h; exact absurd h (by decide))
          (lk_of_mem (mem_base_le o)).symm
        have : 0 ≤ v (o, true) - A := by
          have := le_max_right (G + 2 * (nr l).toList.length) A.natAbs
          omega
        exact ⟨(v (o, true) - A).toNat, by rw [Int.toNat_of_nonneg this]; exact hl⟩
      · rw [ite_eq_right h, ray, ite_eq_right]
        rintro ⟨t, rfl⟩
        refine h fun x hx => ?_
        have hx := (mem_nr x).1 hx
        rw [← L_pt hp ha A hx]
        have : sh (o, false) (MF l) x - sh (o, false) (MF l) (par hp x) = 0 :=
          sh_sub_same (by rw [mem_MF ha, mem_MF ha, par_S hp ha])
        unfold L; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (if S x = true then -1 else 1) * (t : ℤ) * this
    · rw [ite_eq_right h0, zero_mul, ray, ite_eq_right]
      rintro ⟨t, rfl⟩
      apply h0
      have ho2 : o.1.1 % 2 = 0 := by rw [ho.1]
      simp [pt, dep, (kS_single ho2 false).1, (kS_single ho2 false).2, sh_o, ho.1]
  · unfold ind
    rw [Finset.prod_ite_zero, Finset.prod_const_one, if_congr (hG v hv) rfl rfl]
    by_cases h0 : v (o, false) = 0
    · simp only [h0, true_and, ite_true, one_mul, mem_nr]
    · simp [h0]

include hp ha ho in
/-- **The strength of the pole.** -/
theorem alt_value {z : ℂ} {m : ℕ} (hE : E ⊆ pairs l) (hO : Outer E) (hne : l ≠ []) (hn : NC l)
    (hz : IsPrimitiveRoot z m) (hc : ConnB E) (hm : gp l + 1 = m) (hstr : (str (MF l)).card = m)
    (hd : ∀ x ∈ nr l, z ^ dd x ≠ 1) {A : ℤ} {n₀ : ℕ} (hA : sizeC (pt (l := l) A) = n₀) :
    Val z ((1 - X ^ m) * Sr sizeC (ind (Cs l E) (o, false) fun _ => 1))
      (z ^ n₀ / ∏ x ∈ nr l, (1 - z ^ dd x)) := by
  classical
  have hu := MF_up hp ha hE
  have hcut := MF_cut hp ha hO
  have hsz : ∀ v, sizeC (v + sh (o, false) (MF l)) = sizeC v + m := fun v => by
    rw [size_shift mem_base_le hu v, hstr]
  have h0 := sup_ind hne hp ho hE hc fun _ => 1
  have hle : ∀ e ∈ (nr l).toList, ∀ u, |rho o e u| ≤ 1 := fun e _ u => sh_le _ u
  obtain ⟨s1, s2⟩ := Sr_dls (ρ := rho o) (d := dd) h0 (nr l).toList fun e _ v => size_rho ha o e v
  have r1 := sup_ray (v₀ := pt A) hsz (by omega) hA
  have r2 := ray_series (v₀ := pt A) hsz (by omega) hA
  obtain ⟨G, hG⟩ := dls_far hp ha ho hE hO hne A
  have reg := rg_of_vanish hp hn hz hE hc hm
    ((tame_dls (tame_ind quad_one) (nr l).toList hle).sub
      (tame_ray (v₀ := pt A) (o := (o, false)) (lk_connected hc) hcut hu)) (s1.sub r1)
    (fun v hv => by
      by_contra h
      apply hv
      have a1 : dls (rho o) (nr l).toList (ind (Cs l E) (o, false) fun _ => 1) v = 0 := by
        by_contra h'; exact h (dls_zero _ (fun e _ => rho_o e) (fun v => ind_o v) v h')
      have a2 : ray (pt A) (sh (o, false) (MF l)) v = 0 := by
        refine ite_eq_right ?_
        rintro ⟨t, rfl⟩
        apply h
        have ho2 : o.1.1 % 2 = 0 := by rw [ho.1]
        simp [pt, dep, (kS_single ho2 false).1, (kS_single ho2 false).2, sh_o, ho.1]
      rw [a1, a2]; rfl)
    ⟨G, fun _ v hs => by rw [hG v hs, sub_self]⟩
  rw [Sr_sub s1 r1, s2, Finset.prod_map_toList] at reg
  have hz0 : Val z (1 - X ^ m : ℤ⟦X⟧) 0 := by
    have := Val.one_sub (z := z) m; rwa [hz.pow_eq_one, sub_self] at this
  have h1 := (reg.kill hz0).add (Val.X_pow (z := z) n₀)
  rw [zero_add, ← r2] at h1
  have e : (1 - X ^ m) * ((∏ x ∈ nr l, (1 - X ^ dd x : ℤ⟦X⟧)) *
      Sr sizeC (ind (Cs l E) (o, false) fun _ => 1) - Sr sizeC (ray (pt A) (sh (o, false) (MF l))))
      + (1 - X ^ m) * Sr sizeC (ray (pt A) (sh (o, false) (MF l)))
      = (∏ x ∈ nr l, (1 - X ^ dd x : ℤ⟦X⟧)) *
        ((1 - X ^ m) * Sr sizeC (ind (Cs l E) (o, false) fun _ => 1)) := by ring
  rw [e] at h1
  exact h1.div (Val.prod _ fun x _ => Val.one_sub (dd x))
    (Finset.prod_ne_zero_iff.2 fun x hx => sub_ne_zero.2 (hd x hx).symm)

end
end Gaps
