import Gaps.GraphSum

/-! # The signed sum, row by row: `gam l = Π (-3 or 1)` -/

namespace Gaps
variable {l : List ℕ} (hp : ∀ a ∈ l, 1 ≤ a) (ha : Alt l)

/-- The rows with 2 or 3 bars. -/
abbrev OR (l : List ℕ) := {i : Fin l.length // i.1 % 2 = 1}

def ob (i : OR l) (s : Bool) : Bar l := (hub hp i.1.1 i.1.2 s).1
def sg1 (r : ℕ) (hr : r < l.length) : Bar l := (hub hp r hr false).1

theorem ob_row (i : OR l) (s : Bool) : (ob hp i s).1.1 = i.1.1 := hub_row ..
theorem sg1_row (r : ℕ) (hr : r < l.length) : (sg1 hp r hr).1.1 = r := hub_row ..

include ha in
theorem odd_two (i : OR l) : 2 ≤ l[i.1.1]'i.1.2 := by
  rcases (ha.2 _ i.1.2).2 i.2 with h | h <;> omega

theorem ob_fst (i : OR l) : (ob hp i false).2.1 = 0 := by
  have : ob hp i false = ⟨⟨i.1.1, i.1.2⟩, ⟨0, hp _ (List.getElem_mem _)⟩⟩ := by simp [ob, hub, i.2]
  rw [this]
theorem ob_lst (i : OR l) : (ob hp i true).2.1 = l[i.1.1]'i.1.2 - 1 := by
  have h0 : 0 < l[i.1.1]'i.1.2 := hp _ (List.getElem_mem _)
  have : ob hp i true = ⟨⟨i.1.1, i.1.2⟩, ⟨l[i.1.1]'i.1.2 - 1, Nat.sub_lt h0 one_pos⟩⟩ := by
    simp [ob, hub, i.2]
  rw [this]

include ha in
theorem next_lt (i : OR l) : i.1.1 + 1 < l.length := by
  have := ha.1; have := i.1.2; have := i.2; omega

/-- The outer contacts. -/
def kap (p : OR l × (Bool × Bool)) : Bar l × Bar l :=
  if p.2.2 = true then (sg1 hp (p.1.1.1 - 1) (by have := p.1.1.2; omega), ob hp p.1 p.2.1)
  else (ob hp p.1 p.2.1, sg1 hp (p.1.1.1 + 1) (next_lt ha p.1))

include ha in
theorem ob_inj {i i' : OR l} {s s' : Bool} (h : ob hp i s = ob hp i' s') : i = i' ∧ s = s' := by
  have hr : i = i' := Subtype.ext (Fin.ext (by rw [← ob_row hp i s, h, ob_row]))
  subst hr
  refine ⟨rfl, ?_⟩
  have h2 := congrArg (fun B : Bar l => B.2.1) h
  have := odd_two ha i
  cases s <;> cases s' <;> simp only [ob_fst, ob_lst] at h2 <;> first | rfl | omega

theorem kap_inj : Function.Injective (kap hp ha) := by
  rintro ⟨i, s, u⟩ ⟨i', s', u'⟩ h
  have hi := i.2; have hi' := i'.2
  cases u <;> cases u' <;> simp only [kap, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl⟩ := ob_inj hp ha h.1; rfl
  · have := congrArg (fun B : Bar l => B.1.1) h.1
    simp only [ob_row, sg1_row] at this; omega
  · have := congrArg (fun B : Bar l => B.1.1) h.1
    simp only [ob_row, sg1_row] at this; omega
  · obtain ⟨rfl, rfl⟩ := ob_inj hp ha h.2; rfl

def Outs (l : List ℕ) : Finset (Bar l × Bar l) :=
  (pairs l).filter fun p => (p.1.1.1 % 2 = 0 → IsFst p.2 ∨ IsLst p.2) ∧
    (p.1.1.1 % 2 = 1 → IsFst p.1 ∨ IsLst p.1)

theorem outer_iff (E : Finset (Bar l × Bar l)) : Outer E ↔ Outs l ⊆ E := by
  constructor
  · intro h p hp'; obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hp'; exact h p h1 h2 h3
  · intro h p h1 h2 h3; exact h (Finset.mem_filter.2 ⟨h1, h2, h3⟩)

theorem eq_ob {B : Bar l} (h : B.1.1 % 2 = 1) (h1 : IsFst B ∨ IsLst B) :
    ∃ s, B = ob hp ⟨B.1, h⟩ s := by
  rcases h1 with h1 | h1
  · exact ⟨false, bar_ext (ob_row hp ⟨B.1, h⟩ false).symm (by rw [ob_fst]; exact h1)⟩
  · refine ⟨true, bar_ext (ob_row hp ⟨B.1, h⟩ true).symm ?_⟩
    rw [ob_lst]; have h1 : B.2.1 + 1 = l[B.1.1]'B.1.2 := h1; simp only; omega

include ha in
theorem single_eq {B B' : Bar l} (h : B.1.1 = B'.1.1) (he : B.1.1 % 2 = 0) : B = B' := by
  have h1 := (ha.2 _ B.1.2).1 he; have h2 := (ha.2 _ B'.1.2).1 (by omega)
  have := B.2.2; have := B'.2.2
  exact bar_ext h (by omega)

theorem image_kap [DecidableEq (Bar l × Bar l)] : Finset.univ.image (kap hp ha) = Outs l := by
  ext ⟨B, B'⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Outs, Finset.mem_filter, pairs]
  have fl : ∀ (i : OR l) s, IsFst (ob hp i s) ∨ IsLst (ob hp i s) := fun i s => by
    cases s
    · exact Or.inl (ob_fst hp i)
    · right
      have h := ob_lst hp i; have h2 := odd_two ha i
      have h3 : l[(ob hp i true).1.1]'(ob hp i true).1.2 = l[i.1.1]'i.1.2 := by simp only [ob_row]
      change (ob hp i true).2.1 + 1 = _; omega
  constructor
  · rintro ⟨⟨i, s, u⟩, h⟩
    have hi := i.2
    cases u <;> simp only [kap, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> simp only [ob_row, sg1_row]
    · exact ⟨trivial, fun h => by omega, fun _ => fl i s⟩
    · exact ⟨by omega, fun _ => fl i s, fun h => by omega⟩
  · rintro ⟨hr, h1, h2⟩
    rcases Nat.mod_two_eq_zero_or_one B.1.1 with he | he
    · obtain ⟨s, hs⟩ := eq_ob hp (by omega) (h1 he)
      refine ⟨(⟨B'.1, by omega⟩, s, true), ?_⟩
      simp only [kap, ite_true, Prod.mk.injEq]
      exact ⟨single_eq ha (by rw [sg1_row]; omega) (by rw [sg1_row]; omega), hs.symm⟩
    · obtain ⟨s, hs⟩ := eq_ob hp he (h2 he)
      refine ⟨(⟨B.1, he⟩, s, false), ?_⟩
      simp only [kap, Bool.false_eq_true, ite_false, Prod.mk.injEq]
      exact ⟨hs.symm, single_eq ha (by rw [sg1_row]; omega) (by rw [sg1_row]; omega)⟩

section
variable [DecidableEq (Bar l × Bar l)] (F : Finset (OR l × (Bool × Bool)))

theorem up_iff {B : Bar l} (h : B.1.1 % 2 = 1) :
    upC (pairs l \ F.image (kap hp ha)) B ↔ ∀ s, B = ob hp ⟨B.1, h⟩ s → (⟨B.1, h⟩, s, true) ∉ F := by
  constructor
  · rintro ⟨P, hP⟩ s hs hF
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hP
    have hr : P.1.1 + 1 = B.1.1 := (Finset.mem_filter.1 h1).2
    refine h2 (Finset.mem_image.2 ⟨_, hF, ?_⟩)
    simp only [kap, ite_true, Prod.mk.injEq]
    exact ⟨single_eq ha (by rw [sg1_row]; omega) (by rw [sg1_row]; omega), hs.symm⟩
  · intro hF
    have := B.1.2
    refine ⟨sg1 hp (B.1.1 - 1) (by omega), Finset.mem_sdiff.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        have := sg1_row hp (B.1.1 - 1) (by omega); simp only; omega⟩, fun h' => ?_⟩⟩
    obtain ⟨⟨i, s, u⟩, h1, h2⟩ := Finset.mem_image.1 h'
    have hi := i.2
    cases u <;> simp only [kap, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] at h2
    · have := congrArg (fun B : Bar l => B.1.1) h2.1
      simp only [ob_row, sg1_row] at this; omega
    · have e : i = ⟨B.1, h⟩ := Subtype.ext (Fin.ext (by
        have := congrArg (fun B : Bar l => B.1.1) h2.2; simp only [ob_row] at this; exact this))
      subst e; exact hF s h2.2.symm h1

theorem dn_iff {B : Bar l} (h : B.1.1 % 2 = 1) :
    dnC (pairs l \ F.image (kap hp ha)) B ↔ ∀ s, B = ob hp ⟨B.1, h⟩ s → (⟨B.1, h⟩, s, false) ∉ F := by
  constructor
  · rintro ⟨P, hP⟩ s hs hF
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hP
    have hr : B.1.1 + 1 = P.1.1 := (Finset.mem_filter.1 h1).2
    refine h2 (Finset.mem_image.2 ⟨_, hF, ?_⟩)
    simp only [kap, Bool.false_eq_true, ite_false, Prod.mk.injEq]
    exact ⟨hs.symm, single_eq ha (by rw [sg1_row]; omega) (by rw [sg1_row]; omega)⟩
  · intro hF
    refine ⟨sg1 hp (B.1.1 + 1) (next_lt ha ⟨B.1, h⟩), Finset.mem_sdiff.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [sg1_row]⟩, fun h' => ?_⟩⟩
    obtain ⟨⟨i, s, u⟩, h1, h2⟩ := Finset.mem_image.1 h'
    have hi := i.2
    cases u <;> simp only [kap, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] at h2
    · have e : i = ⟨B.1, h⟩ := Subtype.ext (Fin.ext (by
        have := congrArg (fun B : Bar l => B.1.1) h2.1; simp only [ob_row] at this; exact this))
      subst e; exact hF s h2.1.symm h1
    · have := congrArg (fun B : Bar l => B.1.1) h2.1
      simp only [sg1_row] at this; omega

theorem row_ok (i : OR l) :
    ((∃ B : Bar l, B.1.1 = i.1.1 ∧ upC (pairs l \ F.image (kap hp ha)) B ∧
        dnC (pairs l \ F.image (kap hp ha)) B) ∧
      ∀ B : Bar l, B.1.1 = i.1.1 → upC (pairs l \ F.image (kap hp ha)) B ∨
        dnC (pairs l \ F.image (kap hp ha)) B) ↔
      ok (decide (l[i.1.1]'i.1.2 = 3)) (Finset.univ.filter fun q => (i, q) ∈ F) = true := by
  have hi := i.2
  have h2 := odd_two ha i
  have h3 := (ha.2 _ i.1.2).2 i.2
  have ob' : ∀ s, (⟨(ob hp i s).1, by rw [ob_row]; exact hi⟩ : OR l) = i := fun s =>
    Subtype.ext (Fin.ext (ob_row hp i s))
  have hu : ∀ s, upC (pairs l \ F.image (kap hp ha)) (ob hp i s) ↔ (i, s, true) ∉ F := fun s => by
    rw [up_iff hp ha F (by rw [ob_row]; exact hi)]
    simp only [ob']
    exact ⟨fun h => h s rfl, fun h t ht => by rw [← (ob_inj hp ha ht).2]; exact h⟩
  have hd : ∀ s, dnC (pairs l \ F.image (kap hp ha)) (ob hp i s) ↔ (i, s, false) ∉ F := fun s => by
    rw [dn_iff hp ha F (by rw [ob_row]; exact hi)]
    simp only [ob']
    exact ⟨fun h => h s rfl, fun h t ht => by rw [← (ob_inj hp ha ht).2]; exact h⟩
  have cases3 : ∀ B : Bar l, B.1.1 = i.1.1 → (∃ s, B = ob hp i s) ∨
      (l[i.1.1]'i.1.2 = 3 ∧ upC (pairs l \ F.image (kap hp ha)) B ∧
        dnC (pairs l \ F.image (kap hp ha)) B) := by
    intro B hB
    have e : (⟨B.1, by omega⟩ : OR l) = i := Subtype.ext (Fin.ext hB)
    by_cases h : IsFst B ∨ IsLst B
    · obtain ⟨s, hs⟩ := eq_ob hp (by omega) h
      left; refine ⟨s, ?_⟩; rw [e] at hs; exact hs
    · right
      have hno : ∀ s, B ≠ ob hp i s := fun s hs => h (by
        have := (Finset.mem_filter.1 (image_kap hp ha ▸ Finset.mem_image.2
          ⟨(i, s, false), Finset.mem_univ _, rfl⟩ : kap hp ha (i, s, false) ∈ Outs l)).2.2
        simp only [kap, Bool.false_eq_true, ite_false, ob_row] at this
        rw [hs]; exact this hi)
      push Not at h
      have h4 : B.2.1 ≠ 0 := h.1
      have h5 : B.2.1 + 1 ≠ l[B.1.1]'B.1.2 := h.2
      have h6 := B.2.2
      have h7 : l[B.1.1]'B.1.2 = l[i.1.1]'i.1.2 := by simp only [hB]
      refine ⟨by omega, ?_, ?_⟩
      · rw [up_iff hp ha F (by omega)]; intro s hs; rw [e] at hs; exact absurd hs (hno s)
      · rw [dn_iff hp ha F (by omega)]; intro s hs; rw [e] at hs; exact absurd hs (hno s)
  have mid : l[i.1.1]'i.1.2 = 3 → ∃ B : Bar l, B.1.1 = i.1.1 ∧
      upC (pairs l \ F.image (kap hp ha)) B ∧ dnC (pairs l \ F.image (kap hp ha)) B := by
    intro h
    let B : Bar l := ⟨i.1, ⟨1, by change 1 < l[i.1.1]'i.1.2; omega⟩⟩
    rcases cases3 B rfl with ⟨s, hs⟩ | ⟨_, h1⟩
    · exfalso
      have := congrArg (fun B : Bar l => B.2.1) hs
      cases s <;> simp only [ob_fst, ob_lst, B] at this <;> omega
    · exact ⟨B, rfl, h1⟩
  simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, and_assoc]
  constructor
  · rintro ⟨⟨B, hB, h4, h5⟩, h6⟩
    have a := h6 _ (ob_row hp i false); have b := h6 _ (ob_row hp i true)
    rw [hu, hd] at a b
    refine ⟨?_, a, b⟩
    rcases cases3 B hB with ⟨s, rfl⟩ | ⟨h, _⟩
    · rw [hu] at h4; rw [hd] at h5
      cases s
      · exact Or.inl (Or.inr ⟨h4, h5⟩)
      · exact Or.inr ⟨h4, h5⟩
    · exact Or.inl (Or.inl h)
  · rintro ⟨h4, a, b⟩
    refine ⟨?_, fun B hB => ?_⟩
    · rcases h4 with (h | ⟨h, h'⟩) | ⟨h, h'⟩
      · exact mid h
      · exact ⟨_, ob_row hp i false, (hu _).2 h, (hd _).2 h'⟩
      · exact ⟨_, ob_row hp i true, (hu _).2 h, (hd _).2 h'⟩
    · rcases cases3 B hB with ⟨s, rfl⟩ | ⟨_, h, _⟩
      · rw [hu, hd]; cases s; exacts [a, b]
      · exact Or.inl h

end

include hp ha in
theorem gam_eq : gam l = ∏ i : OR l, if l[i.1.1]'i.1.2 = 3 then (1 : ℤ) else -3 := by
  classical
  have h1 : gam l = ∑ E ∈ (pairs l).powerset, if Outs l ⊆ E then cE E else 0 :=
    Finset.sum_congr rfl fun E _ => if_congr (outer_iff E) rfl rfl
  rw [h1, incl_excl cE (fun U => if ConnB U then 1 else 0) (pairs l) (Outs l)
    (Finset.filter_subset _ _) fun U _ => moebius (fun E' => if ConnB E' then (1 : ℤ) else 0) U,
    ← image_kap hp ha]
  have h2 : (Finset.univ.image (kap hp ha)).powerset =
      (Finset.univ : Finset (Finset (OR l × (Bool × Bool)))).image fun F => F.image (kap hp ha) := by
    ext D
    simp only [Finset.mem_powerset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨F, _, rfl⟩ := Finset.subset_image_iff.1 h
      exact ⟨F, rfl⟩
    · rintro ⟨F, rfl⟩; exact Finset.image_subset_image (Finset.subset_univ _)
  rw [h2, Finset.sum_image fun F _ F' _ h => Finset.image_injective (kap_inj hp ha) h]
  have h3 : ∀ F : Finset (OR l × (Bool × Bool)), (-1 : ℤ) ^ (F.image (kap hp ha)).card *
      (if ConnB (pairs l \ F.image (kap hp ha)) then 1 else 0) =
      ∏ i : OR l, ((-1 : ℤ) ^ (Finset.univ.filter fun q => (i, q) ∈ F).card *
        if ok (decide (l[i.1.1]'i.1.2 = 3)) (Finset.univ.filter fun q => (i, q) ∈ F) = true then 1 else 0) := by
    intro F
    rw [Finset.card_image_of_injective _ (kap_inj hp ha), sign_rows, Finset.prod_mul_distrib,
      Finset.prod_ite_zero, Finset.prod_const_one]
    congr 1
    have key : ConnB (pairs l \ F.image (kap hp ha)) ↔ ∀ i ∈ (Finset.univ : Finset (OR l)),
        ok (decide (l[i.1.1]'i.1.2 = 3)) (Finset.univ.filter fun q => (i, q) ∈ F) = true := by
      rw [conn_alt ha Finset.sdiff_subset]
      exact ⟨fun h i _ => (row_ok hp ha F i).1 (h _ i.1.2 i.2), fun h i hi ho =>
        (row_ok hp ha F ⟨⟨i, hi⟩, ho⟩).2 (h ⟨⟨i, hi⟩, ho⟩ (Finset.mem_univ _))⟩
    by_cases hc : ConnB (pairs l \ F.image (kap hp ha))
    · rw [ite_eq_left hc, ite_eq_left (key.1 hc)]
    · rw [ite_eq_right hc, ite_eq_right fun h => hc (key.2 h)]
  refine (Finset.sum_congr rfl fun F _ => h3 F).trans ((sum_rows (fun (i : OR l) G =>
    (-1 : ℤ) ^ G.card * if ok (decide (l[i.1.1]'i.1.2 = 3)) G = true then 1 else 0)).trans ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [sum_ok]; simp

end Gaps
