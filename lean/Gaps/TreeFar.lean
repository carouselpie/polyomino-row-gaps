import Gaps.TreeShift

/-!
# The constraints far along the main cut

If `E` contains all outer contacts, every tree constraint belongs to the system, and every other
constraint of the system points across the main cut. So the main cut is a cut, and far along it the
system says exactly that all tree conditions hold (`far_iff`).
-/

namespace Gaps
variable {l : List ℕ} {E : Finset (Bar l × Bar l)}

/-- `E` contains all contacts of single bars with outer bars. -/
def Outer (E : Finset (Bar l × Bar l)) : Prop :=
  ∀ p ∈ pairs l, (p.1.1.1 % 2 = 0 → IsFst p.2 ∨ IsLst p.2) →
    (p.1.1.1 % 2 = 1 → IsFst p.1 ∨ IsLst p.1) → p ∈ E

theorem mem_contact {B B' : Bar l} (h : (B, B') ∈ E) :
    (((B, false), (B', true), 0) : Co l × Co l × ℤ) ∈ Cs l E ∧
    (((B', false), (B, true), 0) : Co l × Co l × ℤ) ∈ Cs l E :=
  ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, by simp [tcons]⟩),
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, by simp [tcons]⟩)⟩

theorem mem_next {B B' : Bar l} (h1 : B.1.1 = B'.1.1) (h2 : B.2.1 + 1 = B'.2.1) :
    (((B, true), (B', false), 2) : Co l × Co l × ℤ) ∈ Cs l E :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
    ⟨(B, B'), Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext h1, h2⟩, rfl⟩))

/-- The values of side and kind, by the position of the bar. -/
theorem kS_single {B : Bar l} (h : B.1.1 % 2 = 0) (b : Bool) : S (B, b) = b ∧ kd (B, b) = 0 := by
  simp [S, kd, h]
theorem kS_fst {B : Bar l} (h : B.1.1 % 2 = 1) (h1 : IsFst B) (b : Bool) :
    S (B, b) = false ∧ kd (B, b) = if b = true then 1 else 2 := by simp [S, kd, h, h1]
theorem kS_lst {B : Bar l} (h : B.1.1 % 2 = 1) (h1 : ¬ IsFst B) (h2 : IsLst B) (b : Bool) :
    S (B, b) = true ∧ kd (B, b) = if b = true then 2 else 1 := by simp [S, kd, h, h1, h2]
theorem kS_mid {B : Bar l} (h : B.1.1 % 2 = 1) (h1 : ¬ IsFst B) (h2 : ¬ IsLst B) (b : Bool) :
    S (B, b) = b ∧ kd (B, b) = 3 := by simp [S, kd, h, h1, h2]

section
variable (hp : ∀ a ∈ l, 1 ≤ a) (ha : Alt l)
include ha

theorem par_eq {x y : Co l} (h1 : kd y ≤ 1) (h2 : y.1.1.1 = rp x) (h3 : S y = S x) :
    par hp x = y := by
  rw [eq_hub hp ha h1]; unfold par; simp only [h2, h3]

theorem tc_mem (hO : Outer E) {x : Co l} (hx : x.1.1.1 ≠ 0) : tc hp x ∈ Cs l E := by
  have hk1 := par_kd hp ha x
  have hr := par_row hp x
  have hs1 := par_S hp ha x
  obtain ⟨B, b⟩ := x
  generalize hy : par hp (B, b) = y at *
  obtain ⟨D, d⟩ := y
  simp only at hr hx
  have hB := B.2.2; have hD := D.2.2
  have odd2 : ∀ D : Bar l, D.1.1 % 2 = 1 → 2 ≤ l[D.1.1]'D.1.2 := fun D h => by
    rcases (ha.2 _ D.1.2).2 h with h | h <;> omega
  -- contact of the hubs of two rows
  have contact : kd (B, b) ≤ 1 → (D, B) ∈ E := by
    intro hk
    have hrow : D.1.1 + 1 = B.1.1 := by rw [hr, rp, ite_eq_left hk]; simp only; omega
    refine hO _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hrow⟩) (fun h => ?_) fun h => ?_
    · by_contra hn; push Not at hn
      have := (kS_mid (B := B) (by simp only at h; omega) hn.1 hn.2 b).2; omega
    · by_contra hn; push Not at hn
      have := (kS_mid (B := D) h hn.1 hn.2 d).2; omega
  rw [tc, hy]
  rcases Nat.mod_two_eq_zero_or_one B.1.1 with he | he
  · obtain ⟨hs, hk⟩ := kS_single he b
    have hc := mem_contact (contact (by omega))
    have hrow : D.1.1 + 1 = B.1.1 := by rw [hr, rp, ite_eq_left (by omega)]; simp only; omega
    have ho : D.1.1 % 2 = 1 := by omega
    rw [hs] at hs1
    by_cases h1 : IsFst D
    · obtain ⟨a1, a2⟩ := kS_fst ho h1 d
      have hb : b = false := by rw [← hs1, a1]
      have hd : d = true := by by_contra hd; rw [a2, ite_eq_right hd] at hk1; omega
      subst hb hd; simp only [hs, hk]; simpa using hc.2
    · by_cases h2 : IsLst D
      · obtain ⟨a1, a2⟩ := kS_lst ho h1 h2 d
        have hb : b = true := by rw [← hs1, a1]
        have hd : d = false := by
          by_contra hd; rw [a2, ite_eq_left (by simpa using hd)] at hk1; omega
        subst hb hd; simp only [hs, hk]; simpa using hc.1
      · have := (kS_mid ho h1 h2 d).2; omega
  · have h2B := odd2 B he
    -- the parent lies in the same row or is a single bar
    have dsing : D.1.1 % 2 = 0 → d = S (B, b) := fun h => by rw [← hs1, (kS_single h d).1]
    have dodd : D.1.1 % 2 = 1 → (IsFst D ∧ S (B, b) = false ∧ d = true) ∨
        (IsLst D ∧ S (B, b) = true ∧ d = false) := fun ho => by
      by_cases h1 : IsFst D
      · obtain ⟨a1, a2⟩ := kS_fst ho h1 d
        refine Or.inl ⟨h1, by rw [← hs1, a1], ?_⟩
        by_contra hd; rw [a2, ite_eq_right hd] at hk1; omega
      · by_cases h2 : IsLst D
        · obtain ⟨a1, a2⟩ := kS_lst ho h1 h2 d
          refine Or.inr ⟨h2, by rw [← hs1, a1], ?_⟩
          by_contra hd; rw [a2, ite_eq_left (by simpa using hd)] at hk1; omega
        · have := (kS_mid ho h1 h2 d).2; omega
    by_cases h1 : IsFst B
    · obtain ⟨hs, hk⟩ := kS_fst he h1 b
      cases b
      · have hrow : D.1.1 = B.1.1 := by rw [hr, rp, ite_eq_right (by rw [hk]; decide)]
        rcases dodd (by omega) with ⟨c1, _, c2⟩ | ⟨_, c, _⟩
        · have c1 : D.2.1 = 0 := c1
          have h1 : B.2.1 = 0 := h1
          obtain rfl : D = B := bar_ext hrow (by omega)
          subst c2; simp only [hs, hk]; simpa using mem_base_le (E := E) D
        · rw [hs] at c; exact absurd c (by decide)
      · have hc := mem_contact (contact (by rw [hk]; decide))
        have hrow : D.1.1 + 1 = B.1.1 := by
          rw [hr, rp, ite_eq_left (by rw [hk]; decide)]; simp only; omega
        have := dsing (by omega); rw [hs] at this; subst this
        simp only [hs, hk]; simpa using hc.1
    · by_cases h2 : IsLst B
      · obtain ⟨hs, hk⟩ := kS_lst he h1 h2 b
        cases b
        · have hc := mem_contact (contact (by rw [hk]; decide))
          have hrow : D.1.1 + 1 = B.1.1 := by
            rw [hr, rp, ite_eq_left (by rw [hk]; decide)]; simp only; omega
          have := dsing (by omega); rw [hs] at this; subst this
          simp only [hs, hk]; simpa using hc.2
        · have hrow : D.1.1 = B.1.1 := by rw [hr, rp, ite_eq_right (by rw [hk]; decide)]
          rcases dodd (by omega) with ⟨_, c, _⟩ | ⟨c1, _, c2⟩
          · rw [hs] at c; exact absurd c (by decide)
          · have c1 : D.2.1 + 1 = l[D.1.1]'D.1.2 := c1
            have h2 : B.2.1 + 1 = l[B.1.1]'B.1.2 := h2
            have : l[D.1.1]'D.1.2 = l[B.1.1]'B.1.2 := by simp only [hrow]
            obtain rfl : D = B := bar_ext hrow (by omega)
            subst c2; simp only [hs, hk]; simpa using mem_base_le (E := E) D
      · obtain ⟨hs, hk⟩ := kS_mid he h1 h2 b
        have hrow : D.1.1 = B.1.1 := by rw [hr, rp, ite_eq_right (by rw [hk]; decide)]
        have el : l[D.1.1]'D.1.2 = l[B.1.1]'B.1.2 := by simp only [hrow]
        have l3 := (ha.2 _ B.1.2).2 he
        have h1 : B.2.1 ≠ 0 := h1
        have h2 : B.2.1 + 1 ≠ l[B.1.1]'B.1.2 := h2
        rcases dodd (by omega) with ⟨c1, c, c2⟩ | ⟨c1, c, c2⟩
        · have c1 : D.2.1 = 0 := c1
          rw [hs] at c; subst c c2
          simp only [hs, hk]; simpa using mem_next (E := E) (B := D) (B' := B) hrow (by omega)
        · have c1 : D.2.1 + 1 = l[D.1.1]'D.1.2 := c1
          rw [hs] at c; subst c c2
          simp only [hs, hk]; simpa using mem_next (E := E) (B := B) (B' := D) hrow.symm (by omega)

/-- `c` is the constraint between `x` and its parent `y`. -/
theorem tc_of {x y : Co l} (h1 : kd y ≤ 1) (h2 : y.1.1.1 = rp x) (h3 : S y = S x) :
    tc hp x = if S x = (kd x == 0 || kd x == 2) then (y, x, if kd x = 3 then 2 else 0)
      else (x, y, if kd x = 3 then 2 else 0) := by rw [tc, par_eq hp ha h1 h2 h3]

/-- Every constraint of the system points across the main cut or belongs to the trees. -/
theorem cs_cases (hE : E ⊆ pairs l) {c : Co l × Co l × ℤ} (hc : c ∈ Cs l E) :
    (S c.1 = false ∧ S c.2.1 = true) ∨ ∃ x : Co l, x.1.1.1 ≠ 0 ∧ c = tc hp x := by
  have odd2 : ∀ D : Bar l, D.1.1 % 2 = 1 → l[D.1.1]'D.1.2 = 2 ∨ l[D.1.1]'D.1.2 = 3 :=
    fun D h => (ha.2 _ D.1.2).2 h
  have ev1 : ∀ D : Bar l, D.1.1 % 2 = 0 → l[D.1.1]'D.1.2 = 1 := fun D h => (ha.2 _ D.1.2).1 h
  -- a contact between bars of neighbouring rows
  have con : ∀ P Q : Bar l, (P.1.1 + 1 = Q.1.1 ∨ Q.1.1 + 1 = P.1.1) →
      (S (P, false) = false ∧ S (Q, true) = true) ∨
        ∃ x : Co l, x.1.1.1 ≠ 0 ∧ (((P, false), (Q, true), 0) : Co l × Co l × ℤ) = tc hp x := by
    intro P Q hPQ
    rcases Nat.mod_two_eq_zero_or_one P.1.1 with he | he
    · obtain ⟨p1, p2⟩ := kS_single he false
      have ho : Q.1.1 % 2 = 1 := by omega
      by_cases h1 : IsFst Q
      · obtain ⟨q1, q2⟩ := kS_fst ho h1 true
        right
        rcases hPQ with h | h
        · refine ⟨(Q, true), by simp only; omega, ?_⟩
          rw [tc_of hp ha (y := (P, false)) (by omega) (by
            rw [rp, ite_eq_left (by rw [q2]; decide)]; simp only; omega) (by rw [p1, q1])]
          simp [q1, q2]
        · refine ⟨(P, false), by simp only; omega, ?_⟩
          rw [tc_of hp ha (y := (Q, true)) (by rw [q2]; decide) (by
            rw [rp, ite_eq_left (by omega)]; simp only; omega) (by rw [p1, q1])]
          simp [p1, p2]
      · left; refine ⟨p1, ?_⟩
        by_cases h2 : IsLst Q
        · exact (kS_lst ho h1 h2 true).1
        · exact (kS_mid ho h1 h2 true).1
    · have hq : Q.1.1 % 2 = 0 := by omega
      obtain ⟨q1, q2⟩ := kS_single hq true
      by_cases h1 : IsFst P
      · exact Or.inl ⟨(kS_fst he h1 false).1, q1⟩
      by_cases h2 : IsLst P
      · obtain ⟨p1, p2⟩ := kS_lst he h1 h2 false
        right
        rcases hPQ with h | h
        · refine ⟨(Q, true), by simp only; omega, ?_⟩
          rw [tc_of hp ha (y := (P, false)) (by rw [p2]; decide) (by
            rw [rp, ite_eq_left (by omega)]; simp only; omega) (by rw [p1, q1])]
          simp [q1, q2]
        · refine ⟨(P, false), by simp only; omega, ?_⟩
          rw [tc_of hp ha (y := (Q, true)) (by omega) (by
            rw [rp, ite_eq_left (by rw [p2]; decide)]; simp only; omega) (by rw [p1, q1])]
          simp [p1, p2]
      · exact Or.inl ⟨(kS_mid he h1 h2 false).1, q1⟩
  rcases Finset.mem_union.1 hc with hc | hc
  · rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hc
      rcases Nat.mod_two_eq_zero_or_one B.1.1 with he | he
      · exact Or.inl ⟨(kS_single he false).1, (kS_single he true).1⟩
      by_cases h1 : IsFst B
      · obtain ⟨p1, p2⟩ := kS_fst he h1 false; obtain ⟨q1, q2⟩ := kS_fst he h1 true
        refine Or.inr ⟨(B, false), by simp only; omega, ?_⟩
        rw [tc_of hp ha (y := (B, true)) (by rw [q2]; decide) (by
          rw [rp, ite_eq_right (by rw [p2]; decide)]) (by rw [p1, q1])]
        simp [p1, p2]
      by_cases h2 : IsLst B
      · obtain ⟨p1, p2⟩ := kS_lst he h1 h2 false; obtain ⟨q1, q2⟩ := kS_lst he h1 h2 true
        refine Or.inr ⟨(B, true), by simp only; omega, ?_⟩
        rw [tc_of hp ha (y := (B, false)) (by rw [p2]; decide) (by
          rw [rp, ite_eq_right (by rw [q2]; decide)]) (by rw [p1, q1])]
        simp [q1, q2]
      · exact Or.inl ⟨(kS_mid he h1 h2 false).1, (kS_mid he h1 h2 true).1⟩
    · obtain ⟨⟨B, B'⟩, hm, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨_, hr, hn⟩ := Finset.mem_filter.1 hm
      have hr : B.1.1 = B'.1.1 := congrArg Fin.val hr
      have hn : B.2.1 + 1 = B'.2.1 := hn
      have el : l[B.1.1]'B.1.2 = l[B'.1.1]'B'.1.2 := by simp only [hr]
      have hj := B'.2.2
      have ho : B.1.1 % 2 = 1 := by
        by_contra h; have := ev1 B (by omega); omega
      have ho' : B'.1.1 % 2 = 1 := by omega
      have := odd2 B ho
      have n1 : ¬ IsFst B' := fun h => by have h : B'.2.1 = 0 := h; omega
      have n2 : ¬ IsLst B := fun h => by have h : B.2.1 + 1 = l[B.1.1]'B.1.2 := h; omega
      by_cases h1 : IsFst B
      · obtain ⟨p1, p2⟩ := kS_fst ho h1 true
        by_cases h2 : IsLst B'
        · exact Or.inl ⟨p1, (kS_lst ho' n1 h2 false).1⟩
        · obtain ⟨q1, q2⟩ := kS_mid ho' n1 h2 false
          refine Or.inr ⟨(B', false), by simp only; omega, ?_⟩
          rw [tc_of hp ha (y := (B, true)) (by rw [p2]; decide) (by
            rw [rp, ite_eq_right (by omega)]; exact hr) (by rw [p1, q1])]
          simp [q1, q2]
      · obtain ⟨p1, p2⟩ := kS_mid ho h1 n2 true
        have h1' : B.2.1 ≠ 0 := h1
        have h2 : IsLst B' := show B'.2.1 + 1 = l[B'.1.1]'B'.1.2 by omega
        obtain ⟨q1, q2⟩ := kS_lst ho' n1 h2 false
        refine Or.inr ⟨(B, true), by simp only; omega, ?_⟩
        rw [tc_of hp ha (y := (B', false)) (by rw [q2]; decide) (by
          rw [rp, ite_eq_right (by omega)]; exact hr.symm) (by rw [p1, q1])]
        simp [p1, p2]
  · obtain ⟨⟨B, B'⟩, he, hc⟩ := Finset.mem_biUnion.1 hc
    have hrow : B.1.1 + 1 = B'.1.1 := (Finset.mem_filter.1 (hE he)).2
    simp only [tcons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact con B B' (Or.inl hrow)
    · exact con B' B (Or.inr hrow)

/-! ### The main cut -/

include hp in
theorem MF_up (hE : E ⊆ pairs l) : Up (Cs l E) (MF l) := by
  intro c hc h
  rw [mem_MF ha] at h ⊢
  rcases cs_cases hp ha hE hc with ⟨h1, _⟩ | ⟨x, _, rfl⟩
  · rw [h] at h1; exact absurd h1 (by decide)
  · have := par_S hp ha x
    rcases tc_side hp x with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h <;> rw [e2]
    · rw [this]; exact h
    · rw [← this]; exact h

include hp in
theorem MF_cut (hO : Outer E) : Cut (Cs l E) (MF l) := by
  have h0 : 0 < l.length := by have := ha.1; omega
  have conn : ∀ (s : Bool), Connected (Lnk (Cs l E)) {x | S x = s} := by
    intro s
    have key : ∀ n, ∀ x : Co l, S x = s → 2 * x.1.1.1 + (if kd x ≤ 1 then 0 else 1) = n →
        Conn (Lnk (Cs l E)) {x | S x = s} (hub hp 0 h0 s) x := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hs hx
        by_cases h1 : x.1.1.1 = 0
        · have hk : kd x ≤ 1 := by unfold kd; simp [h1]
          have := eq_hub hp ha hk
          rw [this]; simp only [h1, hs]; exact Conn.refl
        · have hs' : S (par hp x) = s := by rw [par_S hp ha, hs]
          refine (ih (2 * (par hp x).1.1.1 + if kd (par hp x) ≤ 1 then 0 else 1) (by
            rw [ite_eq_left (par_kd hp ha x), par_row, ← hx, rp]; split_ifs <;> omega) _ hs' rfl).trans
            (Conn.single hs' hs ?_)
          have hm := tc_mem hp ha hO h1
          have hl := lk_of_mem hm
          rcases tc_side hp x with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at hl
          · exact hl.symm
          · exact hl
    have hsym : ∀ x y, Conn (Lnk (Cs l E)) {x | S x = s} x y → Conn (Lnk (Cs l E)) {x | S x = s} y x := by
      intro x y h
      induction h with
      | refl => exact Conn.refl
      | tail _ h ih => exact (Conn.single h.2.1 h.1 h.2.2.symm).trans ih
    exact fun x hx y hy => (hsym _ _ (key _ x hx rfl)).trans (key _ y hy rfl)
  refine ⟨⟨hub hp 0 h0 true, (mem_MF ha _).2 (hub_spec hp ha ..).1⟩,
    ⟨hub hp 0 h0 false, fun h => ?_⟩, ?_, ?_⟩
  · rw [mem_MF ha, (hub_spec hp ha ..).1] at h; exact absurd h (by decide)
  · have := conn true
    simpa only [mem_MF ha] using this
  · have := conn false
    simpa only [mem_MF ha, Bool.not_eq_true] using this

/-- **Far along the main cut** the system says that all tree conditions hold. -/
theorem far_iff (hE : E ⊆ pairs l) (hO : Outer E) (q : Co l) : ∃ G : ℕ, ∀ v, Sep (Cs l E) G (MF l) v →
    (Sol (Cs l E) q v ↔ v q = 0 ∧ ∀ x : Co l, x.1.1.1 ≠ 0 → cond (kd x) (L hp x v)) := by
  obtain ⟨B, hB⟩ := exists_bound (Cs l E)
  refine ⟨B, fun v hs => and_congr_right fun _ => ⟨fun h x hx => ?_, fun h c hc => ?_⟩⟩
  · exact (tc_sat hp x v).1 (h _ (tc_mem hp ha hO hx))
  · rcases cs_cases hp ha hE hc with ⟨h1, h2⟩ | ⟨x, hx, rfl⟩
    · have := hs _ ((mem_MF ha _).2 h2) _ (fun h => by
        rw [mem_MF ha, h1] at h; exact absurd h (by decide)) (lk_of_mem hc).symm
      have := abs_le.1 (hB c hc); omega
    · exact (tc_sat hp x v).2 (h x hx)

end
end Gaps
