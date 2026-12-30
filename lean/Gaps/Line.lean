import Gaps.Cuts

/-!
# First differences along several shifts, and the series of a ray

If the constraints are, far along a cut, independent conditions `h e (L e v)` with `L e` changed only
by the shift `ρ e`, then the product of the first differences along all `ρ e` is the product of the
differences of the `h e` (`dls_prod`). A single ray `v₀ + t·ρ` has the series `x^(s v₀) / (1 - x^m)`
(`ray_series`).
-/

namespace Gaps
open PowerSeries

variable {ι κ : Type*}

/-- First differences along `ρ e` for `e` in a list. -/
def dls (ρ : κ → ι → ℤ) (es : List κ) (φ : (ι → ℤ) → ℤ) : (ι → ℤ) → ℤ :=
  es.foldr (fun e ψ => Dl (ρ e) ψ) φ

variable {ρ : κ → ι → ℤ} {C : Finset (ι × ι × ℤ)} {o : ι} {s : (ι → ℤ) → ℤ} {φ ψ : (ι → ℤ) → ℤ}

theorem dls_cons (e : κ) (es : List κ) : dls ρ (e :: es) φ = Dl (ρ e) (dls ρ es φ) := rfl

theorem tame_dls [DecidableEq ι] (h : Tame C o φ) (es : List κ) (hρ : ∀ e ∈ es, ∀ u, |ρ e u| ≤ 1) :
    Tame C o (dls ρ es φ) := by
  induction es with
  | nil => exact h
  | cons e es ih => exact (ih fun a ha => hρ a (by simp [ha])).Dl (hρ e (by simp))

theorem Sr_dls (h : Sup s φ) {d : κ → ℕ} (es : List κ)
    (hd : ∀ e ∈ es, ∀ v, s (v + ρ e) = s v + d e) :
    Sup s (dls ρ es φ) ∧ Sr s (dls ρ es φ) = (es.map fun e => (1 - X ^ d e : ℤ⟦X⟧)).prod * Sr s φ := by
  induction es with
  | nil => exact ⟨h, by simp [dls]⟩
  | cons e es ih =>
    obtain ⟨i1, i2⟩ := ih fun a ha => hd a (by simp [ha])
    refine ⟨i1.Dl (hd e (by simp)), ?_⟩
    rw [dls_cons, Sr_Dl i1 (hd e (by simp)), i2, List.map_cons, List.prod_cons, mul_assoc]

theorem dls_zero (es : List κ) (hρ : ∀ e ∈ es, ρ e o = 0) (h : ∀ v, φ v ≠ 0 → v o = 0) :
    ∀ v, dls ρ es φ v ≠ 0 → v o = 0 := by
  induction es with
  | nil => exact h
  | cons e es ih =>
    have ih := ih fun a ha => hρ a (by simp [ha])
    intro v hv
    by_contra h0
    have h1 : dls ρ es φ v = 0 := by by_contra h'; exact h0 (ih v h')
    have h2 : dls ρ es φ (v - ρ e) = 0 := by
      by_contra h'; have := ih _ h'
      rw [Pi.sub_apply, hρ e (by simp), sub_zero] at this; exact h0 this
    apply hv; rw [dls_cons, Dl, h1, h2, sub_zero]

/-- Differences see only a neighbourhood. -/
theorem dls_congr {M : Finset ι} (es : List κ) (hρ : ∀ e ∈ es, ∀ u, |ρ e u| ≤ 1) :
    ∀ {G : ℕ}, (∀ v, Sep C G M v → φ v = ψ v) →
      ∀ v, Sep C (G + 2 * es.length) M v → dls ρ es φ v = dls ρ es ψ v := by
  induction es with
  | nil => intro G h v hv; exact h v (by simpa using hv)
  | cons e es ih =>
    intro G h v hv
    have ih := ih (fun a ha => hρ a (by simp [ha])) h
    have hv' : Sep C (G + 2 * es.length + 2 * 1) M v := hv.mono (by rw [List.length_cons]; omega)
    rw [dls_cons, dls_cons, Dl, Dl, ih v (hv'.mono (by omega)), ih (v - ρ e) (hv'.near fun u => ?_)]
    have := abs_le.1 (hρ e (by simp) u)
    rw [Pi.sub_apply, abs_le]; push_cast; omega

/-- The difference of a product of independent conditions. -/
theorem dls_prod {L : κ → (ι → ℤ) → ℤ} {h : κ → ℤ → ℤ} {η : κ → ℤ} {c : (ι → ℤ) → ℤ} [DecidableEq κ]
    (S : Finset κ) (es : List κ) (hn : es.Nodup) (hS : ∀ e ∈ es, e ∈ S)
    (hc : ∀ e ∈ es, ∀ v, c (v - ρ e) = c v)
    (h1 : ∀ e ∈ es, ∀ v, L e (v - ρ e) = L e v - η e)
    (h2 : ∀ e ∈ es, ∀ e' ∈ S, e' ≠ e → ∀ v, L e' (v - ρ e) = L e' v) (v : ι → ℤ) :
    dls ρ es (fun v => c v * ∏ e ∈ S, h e (L e v)) v =
      c v * ∏ e ∈ S, if e ∈ es then h e (L e v) - h e (L e v - η e) else h e (L e v) := by
  induction es generalizing v with
  | nil => simp [dls]
  | cons e es ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hn
    have ih := ih n2 (fun a ha => hS a (by simp [ha])) (fun a ha => hc a (by simp [ha]))
      (fun a ha => h1 a (by simp [ha])) fun a ha => h2 a (by simp [ha])
    have he := hS e (by simp)
    rw [dls_cons, Dl, ih, ih, hc e (by simp), ← Finset.mul_prod_erase S _ he,
      ← Finset.mul_prod_erase S _ he, ← Finset.mul_prod_erase S _ he, h1 e (by simp)]
    simp only [n1, ite_false, List.mem_cons, true_or, ite_true]
    have e1 : ∏ x ∈ S.erase e, (if x ∈ es then h x (L x (v - ρ e)) - h x (L x (v - ρ e) - η x)
        else h x (L x (v - ρ e))) = ∏ x ∈ S.erase e, (if x ∈ es then h x (L x v) - h x (L x v - η x)
        else h x (L x v)) := Finset.prod_congr rfl fun x hx => by
      obtain ⟨a, b⟩ := Finset.mem_erase.1 hx
      rw [h2 e (by simp) x b a]
    have e2 : ∏ x ∈ S.erase e, (if x = e ∨ x ∈ es then h x (L x v) - h x (L x v - η x)
        else h x (L x v)) = ∏ x ∈ S.erase e, (if x ∈ es then h x (L x v) - h x (L x v - η x)
        else h x (L x v)) := Finset.prod_congr rfl fun x hx => by
      simp only [(Finset.mem_erase.1 hx).1, false_or]
    rw [e1, e2]; ring

/-! ### Rays -/

open Classical in
/-- The indicator of the ray `v₀, v₀ + σ, v₀ + 2σ, …`. -/
noncomputable def ray (v₀ σ : ι → ℤ) : (ι → ℤ) → ℤ :=
  fun v => if ∃ t : ℕ, v = v₀ + (t : ℤ) • σ then 1 else 0

variable {v₀ σ : ι → ℤ} {m n₀ : ℕ}

theorem size_ray (hs : ∀ v, s (v + σ) = s v + m) (t : ℕ) : s (v₀ + (t : ℤ) • σ) = s v₀ + t * m := by
  induction t with
  | zero => simp
  | succ t ih =>
    have : v₀ + ((t + 1 : ℕ) : ℤ) • σ = v₀ + (t : ℤ) • σ + σ := by push_cast; rw [add_smul, one_smul, add_assoc]
    rw [this, hs, ih]; push_cast; ring

theorem sup_ray (hs : ∀ v, s (v + σ) = s v + m) (hm : 0 < m) (h0 : s v₀ = n₀) : Sup s (ray v₀ σ) := by
  have h : ∀ v, ray v₀ σ v ≠ 0 → ∃ t : ℕ, v = v₀ + (t : ℤ) • σ := fun v hv => by
    by_contra h; exact hv (ite_eq_right h)
  classical
  refine ⟨fun v hv => ?_, fun n => ?_⟩
  · obtain ⟨t, rfl⟩ := h v hv; rw [size_ray hs, h0]; positivity
  · refine ((Finset.range (n + 1)).image fun t : ℕ => v₀ + (t : ℤ) • σ).finite_toSet.subset ?_
    rintro v ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := h v h1
    rw [size_ray hs, h0] at h2
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨t, Finset.mem_range.2 ?_, rfl⟩)
    have : n₀ + t * m = n := by exact_mod_cast h2
    nlinarith

theorem ray_series (hs : ∀ v, s (v + σ) = s v + m) (hm : 0 < m) (h0 : s v₀ = n₀) :
    (1 - X ^ m) * Sr s (ray v₀ σ) = X ^ n₀ := by
  classical
  have hsup := sup_ray (v₀ := v₀) hs hm h0
  have inj : ∀ t t' : ℕ, v₀ + (t : ℤ) • σ = v₀ + (t' : ℤ) • σ → t = t' := fun t t' h => by
    have := congrArg s h
    rw [size_ray hs, size_ray hs] at this
    have h : t * m = t' * m := by have := add_left_cancel this; exact_mod_cast this
    exact Nat.eq_of_mul_eq_mul_right hm h
  have e : Dl σ (ray v₀ σ) = fun v => if v = v₀ then 1 else 0 := by
    funext v
    rw [Dl]; unfold ray
    by_cases h : ∃ t : ℕ, v = v₀ + (t : ℤ) • σ
    · obtain ⟨t, rfl⟩ := h
      rw [ite_eq_left ⟨t, rfl⟩]
      cases t with
      | zero =>
        have : ¬ ∃ t : ℕ, v₀ + ((0 : ℕ) : ℤ) • σ - σ = v₀ + (t : ℤ) • σ := fun ⟨t, h⟩ => by
          have := inj 0 (t + 1) (by
            rw [eq_add_of_sub_eq h]; push_cast; rw [add_smul, one_smul, add_assoc])
          omega
        rw [ite_eq_right this]; simp
      | succ t =>
        rw [ite_eq_left ⟨t, by push_cast; rw [add_smul, one_smul, ← add_assoc, add_sub_cancel_right]⟩]
        rw [ite_eq_right fun h => by have := inj (t + 1) 0 (by simpa using h); omega]; rfl
    · have h' : ¬ ∃ t : ℕ, v - σ = v₀ + (t : ℤ) • σ := fun ⟨t, h'⟩ => h ⟨t + 1, by
        rw [eq_add_of_sub_eq h']; push_cast; rw [add_smul, one_smul, add_assoc]⟩
      rw [ite_eq_right h, ite_eq_right h', ite_eq_right fun a => h ⟨0, by simp [a]⟩]; rfl
  rw [← Sr_Dl hsup hs, e]
  ext n
  rw [coeff_Sr n (F := {v₀}) fun v h _ => by
    rw [Finset.mem_singleton]; by_contra h'; exact h (ite_eq_right h'), Finset.sum_singleton,
    coeff_X_pow, h0]
  simp only [ite_true]
  by_cases h : n = n₀
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right fun a => h (by exact_mod_cast a.symm)]

/-- A ray along a cut is tame. -/
theorem tame_ray [DecidableEq ι] (hc : Connected (Lnk C) Set.univ) {M : Finset ι} (hM : Cut C M) (hu : Up C M) :
    Tame C o (ray v₀ (sh o M)) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ x y, Lnk C x y → |v₀ x - v₀ y| ≤ B := by
    refine ⟨∑ c ∈ C, (v₀ c.1 - v₀ c.2.1).natAbs, fun x y ⟨d, h⟩ => ?_⟩
    rcases h with h | h
    · rw [Int.abs_eq_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun c : ι × ι × ℤ => (v₀ c.1 - v₀ c.2.1).natAbs)
        (fun _ _ => Nat.zero_le _) h
    · rw [abs_sub_comm, Int.abs_eq_natAbs]
      exact_mod_cast Finset.single_le_sum (f := fun c : ι × ι × ℤ => (v₀ c.1 - v₀ c.2.1).natAbs)
        (fun _ _ => Nat.zero_le _) h
  have cross : ∀ x ∈ M, ∀ y ∉ M, sh o M x - sh o M y = 1 := fun x hx y hy => by
    unfold sh; rw [ite_eq_left hx, ite_eq_right hy]; ring
  -- a link across `N` that is not a link across `M` in the same direction
  have bad : ∀ N : Finset ι, N ≠ M → (∃ x, x ∈ N) → (∃ y, y ∉ N) →
      ∃ x ∈ N, ∃ y ∉ N, Lnk C x y ∧ ¬ (x ∈ M ∧ y ∉ M) := by
    intro N hne ⟨a, ha⟩ ⟨b, hb⟩
    by_contra hno
    push Not at hno
    obtain ⟨x, _, hx, y, _, hy, hxy⟩ := exists_crossing (P := {u | u ∈ N}) hc trivial ha
      (Set.mem_univ b) hb
    obtain ⟨h1, h2⟩ := hno x hx y hy hxy
    apply hne
    ext u
    constructor
    · intro h
      by_contra h'
      obtain ⟨p, hp, hp1, q, hq, hq1, hpq⟩ := exists_crossing (P := {u | u ∈ N}) hM.2.2.2
        (x := u) (y := y) h' h h2 hy
      exact hp (hno p hp1 q hq1 hpq).1
    · intro h
      by_contra h'
      obtain ⟨p, hp, hp1, q, hq, hq1, hpq⟩ := exists_crossing (P := {u | u ∈ N}) hM.2.2.1
        (x := x) (y := u) h1 hx h h'
      exact (hno p hp1 q hq1 hpq).2 hq
  have off : ∀ N : Finset ι, N ≠ M → (∃ x, x ∈ N) → (∃ y, y ∉ N) → ∀ v z : ι → ℤ,
      Sep C (B + 6) N v → (∀ u, |z u - v u| ≤ 3) → ray v₀ (sh o M) z = 0 := by
    intro N hne h1 h2 v z hs hz
    refine ite_eq_right fun ⟨t, ht⟩ => ?_
    obtain ⟨x, hx, y, hy, hxy, h⟩ := bad N hne h1 h2
    have := hs x hx y hy hxy
    have a1 := abs_le.1 (hz x); have a2 := abs_le.1 (hz y); have a3 := abs_le.1 (hB x y hxy)
    have e1 := congrFun ht x; have e2 := congrFun ht y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    have : (t : ℤ) * sh o M x - t * sh o M y ≤ 0 := by
      rw [← mul_sub]
      refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
      unfold sh
      by_cases i : x ∈ M <;> by_cases j : y ∈ M <;> simp [i, j]
      exact h ⟨i, j⟩
    push_cast at *; omega
  refine ⟨B + 6, fun N v hs => ⟨fun hN => ?_, fun hN => ?_⟩⟩
  · have hle : ∀ (j : ℤ), 0 ≤ j → j ≤ 3 → ∀ z : ι → ℤ, (∀ u, z u = v u - j * sh o N u) →
        ∀ u, |z u - v u| ≤ 3 := fun j j0 j3 z hz u => by
      have := abs_le.1 (sh_le (o := o) N u)
      rw [hz, abs_le]; constructor <;> nlinarith
    have hz1 : ∀ u, (v - sh o N) u = v u - 1 * sh o N u := fun u => by simp
    have hz2 : ∀ u, (v - sh o N - sh o N) u = v u - 2 * sh o N u := fun u => by
      simp only [Pi.sub_apply]; ring
    have hz3 : ∀ u, (v - sh o N - sh o N - sh o N) u = v u - 3 * sh o N u := fun u => by
      simp only [Pi.sub_apply]; ring
    rw [D3_apply]
    by_cases h1 : ∃ x, x ∈ N
    · by_cases h2 : ∃ y, y ∉ N
      · by_cases hne : N = M
        · subst hne
          have key : ∀ (j : ℕ), j ≤ 3 → ∀ z : ι → ℤ, (∀ u, z u = v u - j * sh o N u) →
              ray v₀ (sh o N) z = ray v₀ (sh o N) v := by
            intro j hj z hz
            have hz' : v = z + (j : ℤ) • sh o N := funext fun u => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz]; ring
            have hiff : (∃ t : ℕ, z = v₀ + (t : ℤ) • sh o N) ↔ ∃ t : ℕ, v = v₀ + (t : ℤ) • sh o N := by
              refine ⟨fun ⟨t, ht⟩ => ⟨t + j, by
                rw [hz', ht]; push_cast; rw [add_smul, add_assoc]⟩, fun ⟨t, ht⟩ => ?_⟩
              obtain ⟨x, _, hx, y, _, hy, hxy⟩ := exists_crossing (P := {u | u ∈ N}) hc
                trivial h1.choose_spec (Set.mem_univ h2.choose) h2.choose_spec
              have h3 := hs x hx y hy hxy
              have a3 := abs_le.1 (hB x y hxy)
              have e1 := congrFun ht x; have e2 := congrFun ht y
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
              have h4 : (t : ℤ) * sh o N x - t * sh o N y = t := by
                rw [← mul_sub, cross x hx y hy, mul_one]
              have h5 : j ≤ t := by push_cast at h3; omega
              refine ⟨t - j, ?_⟩
              have : z = v - (j : ℤ) • sh o N := by rw [hz']; abel
              rw [this, ht, Nat.cast_sub h5, sub_smul]; abel
            by_cases h : ∃ t : ℕ, v = v₀ + (t : ℤ) • sh o N
            · rw [ray, ray, ite_eq_left h, ite_eq_left (hiff.2 h)]
            · rw [ray, ray, ite_eq_right h, ite_eq_right fun a => h (hiff.1 a)]
          rw [key 1 (by omega) (v - sh o N) (by exact_mod_cast hz1),
            key 2 (by omega) (v - sh o N - sh o N) (by exact_mod_cast hz2),
            key 3 (by omega) (v - sh o N - sh o N - sh o N) (by exact_mod_cast hz3)]; ring
        · rw [off N hne h1 h2 v v hs (by simp), off N hne h1 h2 v _ hs (hle 1 (by omega) (by omega) _ hz1),
            off N hne h1 h2 v _ hs (hle 2 (by omega) (by omega) _ hz2),
            off N hne h1 h2 v _ hs (hle 3 (by omega) (by omega) _ hz3)]; ring
      · push Not at h2
        have : sh o N = 0 := funext fun u => by simp [sh, h2]
        simp only [this, sub_zero]; ring
    · push Not at h1
      have : sh o N = 0 := funext fun u => by simp [sh, h1]
      simp only [this, sub_zero]; ring
  · have hNM : N ≠ M := fun h => hN (h ▸ hu)
    unfold Up at hN
    push Not at hN
    obtain ⟨c, _, h1, h2⟩ := hN
    exact off N hNM ⟨_, h1⟩ ⟨_, h2⟩ v v hs (by simp)

end Gaps
