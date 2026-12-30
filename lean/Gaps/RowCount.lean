import Gaps.Coords
import Gaps.Excess
import Gaps.Lists

/-!
# Which cuts stretch how many bars

A cut `M` of the constraints `Cs l E` stretches the bars whose first column stays and whose last
column moves. There are at most `gp l + 1` of them (`stretched_le`). If there are exactly
`gp l + 1`, the shape alternates between single bars and rows with 2 or 3 bars, `M` is determined
by the shape, and `E` contains all contacts with the outer bars (`stretched_eq`).
-/

namespace Gaps
variable {l : List ℕ} {E : Finset (Bar l × Bar l)} {M : Finset (Co l)}

/-- The bars stretched by moving `M`. -/
def str (M : Finset (Co l)) : Finset (Bar l) :=
  Finset.univ.filter fun B => (B, false) ∉ M ∧ (B, true) ∈ M

theorem lk_cases {x y : Co l} (h : Lnk (Cs l E) x y) :
    x.1.1.1 = y.1.1.1 ∨ (bg E x.1 y.1 ∧ x.2 ≠ y.2) := by
  have key : ∀ {x y : Co l} {d : ℤ}, (x, y, d) ∈ Cs l E →
      x.1.1.1 = y.1.1.1 ∨ (bg E x.1 y.1 ∧ x.2 ≠ y.2) := by
    intro x y d h
    rcases Finset.mem_union.1 h with h | h
    · left
      rcases Finset.mem_union.1 h with h | h
      · obtain ⟨B, _, e⟩ := Finset.mem_image.1 h
        simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, _⟩ := e; rfl
      · obtain ⟨p, hp, e⟩ := Finset.mem_image.1 h
        have := (Finset.mem_filter.1 hp).2.1
        simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl, _⟩ := e; exact congrArg Fin.val this
    · right
      obtain ⟨e, he, h⟩ := Finset.mem_biUnion.1 h
      simp only [tcons, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact ⟨Or.inl he, by simp⟩
      · exact ⟨Or.inr he, by simp⟩
  obtain ⟨d, h | h⟩ := h
  · exact key h
  · rcases key h with h | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨bg_symm _ _ h1, h2.symm⟩

theorem mem_base_le (B : Bar l) : (((B, false), (B, true), 0) : Co l × Co l × ℤ) ∈ Cs l E :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩))

theorem mem_base_next {i : Fin l.length} {j k : Fin (l[i.1]'i.2)} (h : j.1 + 1 = k.1) :
    (((⟨i, j⟩, true), (⟨i, k⟩, false), 2) : Co l × Co l × ℤ) ∈ Cs l E :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2
    ⟨(⟨i, j⟩, ⟨i, k⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, h⟩, rfl⟩))

/-- In a row, everything to the right of a moving end moves. -/
theorem up_row (hu : Up (Cs l E) M) {i : Fin l.length} {j k : Fin (l[i.1]'i.2)} (hjk : j < k)
    (h : ((⟨i, j⟩, true) : Co l) ∈ M) : ((⟨i, k⟩, false) : Co l) ∈ M := by
  have key : ∀ (m : ℕ) (hm : j.1 + 1 + m < l[i.1]'i.2),
      ((⟨i, ⟨j.1 + 1 + m, hm⟩⟩, false) : Co l) ∈ M := by
    intro m
    induction m with
    | zero => intro hm; exact hu _ (mem_base_next (j := j) (k := ⟨j.1 + 1 + 0, hm⟩) rfl) h
    | succ m ih =>
      intro hm
      have h1 := hu _ (mem_base_le (E := E) ⟨i, ⟨j.1 + 1 + m, by omega⟩⟩) (ih (by omega))
      exact hu _ (mem_base_next (j := ⟨j.1 + 1 + m, by omega⟩) (k := ⟨j.1 + 1 + (m + 1), hm⟩) rfl) h1
  have hjk : j.1 < k.1 := hjk
  have := key (k.1 - (j.1 + 1)) (by omega)
  have e : (⟨j.1 + 1 + (k.1 - (j.1 + 1)), by omega⟩ : Fin (l[i.1]'i.2)) = k :=
    Fin.ext (by simp only; omega)
  rwa [e] at this

/-- Row `i` has a coordinate that stays / moves; a bar that stays / moves entirely. -/
def inS (M : Finset (Co l)) (i : ℕ) : Prop := ∃ x : Co l, x.1.1.1 = i ∧ x ∉ M
def inM (M : Finset (Co l)) (i : ℕ) : Prop := ∃ x : Co l, x.1.1.1 = i ∧ x ∈ M
def stay (M : Finset (Co l)) (i : ℕ) : Prop := ∃ B : Bar l, B.1.1 = i ∧ (B, true) ∉ M
def move (M : Finset (Co l)) (i : ℕ) : Prop := ∃ B : Bar l, B.1.1 = i ∧ (B, false) ∈ M

/-- The number of stretched bars in a row. -/
def stR (M : Finset (Co l)) (i : ℕ) : ℕ := ((str M).filter fun B => B.1.1 = i).card
/-- The excess of a row: gaps minus stretched bars. -/
def exc (M : Finset (Co l)) (i : ℕ) : ℤ := (l.getD i 0 : ℤ) - 1 - stR M i

theorem stR_le (hu : Up (Cs l E) M) (i : ℕ) : stR M i ≤ 1 := by
  rw [stR, Finset.card_le_one]
  rintro ⟨a, j⟩ ha ⟨b, k⟩ hb
  simp only [str, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  obtain rfl : a = b := Fin.ext (ha.2.trans hb.2.symm)
  rcases lt_trichotomy j k with h | h | h
  · exact absurd (up_row hu h ha.1.2) hb.1.1
  · rw [h]
  · exact absurd (up_row hu h hb.1.2) ha.1.1

theorem card_row (i : ℕ) : (Finset.univ.filter fun B : Bar l => B.1.1 = i).card = l.getD i 0 := by
  by_cases hi : i < l.length
  · have : (Finset.univ.filter fun B : Bar l => B.1.1 = i)
        = (Finset.univ : Finset (Fin (l[i]))).image fun j => (⟨⟨i, hi⟩, j⟩ : Bar l) := by
      ext ⟨⟨a, ha⟩, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro rfl; exact ⟨j, rfl⟩
      · rintro ⟨k, hk⟩; exact (congrArg (fun B : Bar l => B.1.1) hk).symm
    rw [this, Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_univ,
      Fintype.card_fin, List.getD_eq_getElem _ _ hi]
  · rw [List.getD_eq_default _ _ (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro B _ h; exact hi (h ▸ B.1.2)

open Classical in
/-- A row contains its stretched bars, and a further bar each if some bar stays or moves. -/
theorem row_ge (hu : Up (Cs l E) M) (i : ℕ) :
    stR M i + (if stay M i then 1 else 0) + (if move M i then 1 else 0) ≤ l.getD i 0 := by
  rw [← card_row]
  have hd : ∀ B : Bar l, (B, false) ∈ M → (B, true) ∈ M := fun B h => hu _ (mem_base_le B) h
  have e1 : (if stay M i then 1 else 0) ≤
      (Finset.univ.filter fun B : Bar l => B.1.1 = i ∧ (B, true) ∉ M).card := by
    split_ifs with h
    · obtain ⟨B, h1, h2⟩ := h
      exact Finset.card_pos.2 ⟨B, by simp [h1, h2]⟩
    · exact Nat.zero_le _
  have e2 : (if move M i then 1 else 0) ≤
      (Finset.univ.filter fun B : Bar l => B.1.1 = i ∧ (B, false) ∈ M).card := by
    split_ifs with h
    · obtain ⟨B, h1, h2⟩ := h
      exact Finset.card_pos.2 ⟨B, by simp [h1, h2]⟩
    · exact Nat.zero_le _
  have e3 : (Finset.univ.filter fun B : Bar l => B.1.1 = i).card = stR M i +
      (Finset.univ.filter fun B : Bar l => B.1.1 = i ∧ (B, true) ∉ M).card +
      (Finset.univ.filter fun B : Bar l => B.1.1 = i ∧ (B, false) ∈ M).card := by
    rw [stR, str, Finset.filter_filter, ← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · congr 1; ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      have := hd B; tauto
    · rw [Finset.disjoint_left]; intro B h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
      have := hd B; tauto
    · rw [Finset.disjoint_left]; intro B h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      tauto
  omega

theorem sum_exc (M : Finset (Co l)) (hpos : ∀ a ∈ l, 1 ≤ a) :
    Rows.T (exc M) l.length = (gp l : ℤ) - (str M).card := by
  have h1 : (str M).card = ∑ i ∈ Finset.range l.length, stR M i :=
    Finset.card_eq_sum_card_fiberwise fun B _ => Finset.mem_range.2 B.1.2
  have h2 : (gp l : ℤ) = ∑ i ∈ Finset.range l.length, ((l.getD i 0 : ℤ) - 1) := by
    clear h1 M
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ', gp_cons]
      have := ih fun b hb => hpos b (by simp [hb])
      have ha := hpos a (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      push_cast; rw [this, Nat.cast_sub ha]; ring
  rw [h1, h2, Rows.T]; push_cast
  rw [← Finset.sum_sub_distrib]; rfl

/-- Inside a connected set of coordinates, consecutive rows are joined by a contact. -/
theorem link_rows (hE : E ⊆ pairs l) {Z : Set (Co l)} (hZ : Connected (Lnk (Cs l E)) Z) {i : ℕ}
    (hi : ∃ x ∈ Z, x.1.1.1 ≤ i) (hk : ∃ x ∈ Z, i < x.1.1.1) :
    ∃ x ∈ Z, ∃ y ∈ Z, x.1.1.1 = i ∧ y.1.1.1 = i + 1 ∧ bg E x.1 y.1 ∧ x.2 ≠ y.2 := by
  obtain ⟨a, ha, hai⟩ := hi; obtain ⟨b, hb, hbi⟩ := hk
  obtain ⟨x, hx, hx1, y, hy, hy1, h⟩ := exists_crossing (P := {x : Co l | x.1.1.1 ≤ i}) hZ ha hai hb
    (by simpa using hbi)
  have hx1 : x.1.1.1 ≤ i := hx1
  have hy1 : i < y.1.1.1 := by simpa using hy1
  rcases lk_cases h with h | ⟨h, h'⟩
  · omega
  · have : x.1.1.1 + 1 = y.1.1.1 ∨ y.1.1.1 + 1 = x.1.1.1 :=
      h.imp (fun h => (Finset.mem_filter.1 (hE h)).2) fun h => (Finset.mem_filter.1 (hE h)).2
    exact ⟨x, hx, y, hy, by omega, by omega, h, h'⟩

theorem rows_of_cut (hE : E ⊆ pairs l) (hpos : ∀ a ∈ l, 1 ≤ a) (hc : Cut (Cs l E) M)
    (hu : Up (Cs l E) M) :
    Rows l.length (exc M) (fun i => inS M i ∧ inM M i) (stay M) (move M) (fun _ => True) := by
  classical
  have hd : ∀ B : Bar l, (B, false) ∈ M → (B, true) ∈ M := fun B h => hu _ (mem_base_le B) h
  have hl : ∀ i < l.length, 1 ≤ l.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
  refine ⟨fun i hi hI => ?_, fun i hi hI hP hQ => ?_, fun i hi hI h => ?_, fun i hi _ hP hQ => ?_,
    fun i hi h1 h2 => ?_, fun i hi h1 h2 => ?_, fun i j k hij hjk hk h1 h2 => ⟨?_, ?_⟩⟩
  · have : stR M i = 0 := by
      rw [stR, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B hB h
      have := (Finset.mem_filter.1 hB).2
      exact hI ⟨⟨(B, false), h, this.1⟩, ⟨(B, true), h, this.2⟩⟩
    have := hl i hi
    rw [exc]; omega
  · have : stR M i = l.getD i 0 := by
      rw [← card_row, stR, str, Finset.filter_filter]
      congr 1; ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.2, fun h => ⟨⟨fun h' => hQ ⟨B, h, h'⟩, ?_⟩, h⟩⟩
      by_contra h'; exact hP ⟨B, h, h'⟩
    have h1 := stR_le hu i; have := hl i hi
    rw [exc]; omega
  · have := row_ge hu i
    rw [exc]
    rcases h with h | h <;> rw [ite_eq_left h] at this <;> omega
  · have := row_ge hu i
    rw [exc]; rw [ite_eq_left hP, ite_eq_left hQ] at this; omega
  · obtain ⟨⟨a, ha, ha'⟩, _⟩ := h1; obtain ⟨⟨b, hb, hb'⟩, _⟩ := h2
    obtain ⟨x, hx, y, hy, e1, e2, _, hne⟩ := link_rows hE hc.2.2.2 (i := i)
      ⟨a, ha', by omega⟩ ⟨b, hb', by omega⟩
    obtain ⟨x, zx⟩ := x; obtain ⟨y, zy⟩ := y
    cases zx
    · cases zy
      · exact absurd rfl hne
      · exact Or.inr ⟨y, e2, hy⟩
    · exact Or.inl ⟨x, e1, hx⟩
  · obtain ⟨_, ⟨a, ha, ha'⟩⟩ := h1; obtain ⟨_, ⟨b, hb, hb'⟩⟩ := h2
    obtain ⟨x, hx, y, hy, e1, e2, _, hne⟩ := link_rows hE hc.2.2.1 (i := i)
      ⟨a, ha', by omega⟩ ⟨b, hb', by omega⟩
    obtain ⟨x, zx⟩ := x; obtain ⟨y, zy⟩ := y
    cases zx
    · exact Or.inl ⟨x, e1, hx⟩
    · cases zy
      · exact Or.inr ⟨y, e2, hy⟩
      · exact absurd rfl hne
  · obtain ⟨⟨a, ha, ha'⟩, _⟩ := h1; obtain ⟨⟨b, hb, hb'⟩, _⟩ := h2
    obtain ⟨x, hx, _, _, e1, _⟩ := link_rows hE hc.2.2.2 (i := j)
      ⟨a, ha', by omega⟩ ⟨b, hb', by omega⟩
    exact ⟨x, e1, hx⟩
  · obtain ⟨_, ⟨a, ha, ha'⟩⟩ := h1; obtain ⟨_, ⟨b, hb, hb'⟩⟩ := h2
    obtain ⟨x, hx, _, _, e1, _⟩ := link_rows hE hc.2.2.1 (i := j)
      ⟨a, ha', by omega⟩ ⟨b, hb', by omega⟩
    exact ⟨x, e1, hx⟩

/-- **A cut stretches at most `gp l + 1` bars.** -/
theorem stretched_le (hE : E ⊆ pairs l) (hpos : ∀ a ∈ l, 1 ≤ a) (hc : Cut (Cs l E) M)
    (hu : Up (Cs l E) M) : (str M).card ≤ gp l + 1 := by
  have := (rows_of_cut hE hpos hc hu).T_ge l.length le_rfl
  rw [sum_exc M hpos] at this; omega

/-! ### The extreme case -/

/-- Single bars alternate with rows of 2 or 3 bars, beginning and ending with a single bar. -/
def Alt (l : List ℕ) : Prop := l.length % 2 = 1 ∧ ∀ (i : ℕ) (h : i < l.length),
  (i % 2 = 0 → l[i] = 1) ∧ (i % 2 = 1 → l[i] = 2 ∨ l[i] = 3)

/-- The first bar of its row / the last bar of its row. -/
def IsFst (B : Bar l) : Prop := B.2.1 = 0
def IsLst (B : Bar l) : Prop := B.2.1 + 1 = l[B.1.1]'B.1.2

/-- What moves in the extreme case. -/
def Mst (x : Co l) : Prop :=
  if x.1.1.1 % 2 = 0 then x.2 = true else IsLst x.1 ∨ (x.2 = true ∧ ¬ IsFst x.1)

theorem nc_getElem {l : List ℕ} (h : NC l) (i : ℕ) (hi : i + 1 < l.length) :
    ¬ (l[i] = 1 ∧ l[i + 1] = 1) := by
  rintro ⟨h1, h2⟩
  refine not_nc_append (β := l.take (i + 1)) (l := l.drop (i + 1)) ?_ ?_ (by
    rwa [List.take_append_drop])
  · rw [List.getLast?_eq_getElem?, List.length_take, List.getElem?_take]
    rw [ite_eq_left (by omega), show min (i + 1) l.length - 1 = i by omega,
      List.getElem?_eq_getElem (by omega), h1]
  · rw [List.head?_drop, List.getElem?_eq_getElem hi, h2]

theorem stretched_eq (hE : E ⊆ pairs l) (hpos : ∀ a ∈ l, 1 ≤ a) (hn : NC l)
    (hc : Cut (Cs l E) M) (hu : Up (Cs l E) M) (h : (str M).card = gp l + 1) :
    Alt l ∧ (∀ x, x ∈ M ↔ Mst x) ∧
      ∀ p ∈ pairs l, (p.1.1.1 % 2 = 0 → IsFst p.2 ∨ IsLst p.2) →
        (p.1.1.1 % 2 = 1 → IsFst p.1 ∨ IsLst p.1) → p ∈ E := by
  classical
  have hd : ∀ B : Bar l, (B, false) ∈ M → (B, true) ∈ M := fun B h => hu _ (mem_base_le B) h
  have hR := rows_of_cut hE hpos hc hu
  have hT : Rows.T (exc M) l.length = -1 := by rw [sum_exc M hpos]; omega
  have hR' : Rows l.length (exc M) (fun i => inS M i ∧ inM M i) (stay M) (move M)
      (fun i => l.getD i 0 = 1) := ⟨hR.1, hR.2, hR.3, hR.4, hR.5, hR.6, hR.7⟩
  obtain ⟨hodd, hpat⟩ := hR'.eq_case (fun i hi hI hP hQ => by
      have h1 := hR.neg i hi hI hP hQ
      have h2 := stR_le hu i
      have h3 : 1 ≤ l.getD i 0 := by
        rw [List.getD_eq_getElem _ _ hi]; exact hpos _ (List.getElem_mem hi)
      rw [exc] at h1; omega)
    (fun i hi hI hx => by
      have h4 : stR M i = 0 := by
        rw [stR, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro B hB h
        have := (Finset.mem_filter.1 hB).2
        exact hI ⟨⟨(B, false), h, this.1⟩, ⟨(B, true), h, this.2⟩⟩
      rw [exc] at hx; omega)
    (fun i hi h1 h2 => nc_getElem hn i hi (by
      rw [List.getD_eq_getElem _ _ (by omega)] at h1
      rw [List.getD_eq_getElem _ _ hi] at h2; exact ⟨h1, h2⟩)) hT
  -- the rows
  have even : ∀ (i : ℕ) (hi : i < l.length), i % 2 = 0 → l[i] = 1 ∧ ¬ stay M i ∧ ¬ move M i := by
    intro i hi he
    obtain ⟨hP, hQ⟩ := (hpat i hi).2.1 he
    have h1 := hR.neg i hi (hpat i hi).1 hP hQ
    have h2 := stR_le hu i
    have h3 := hpos _ (List.getElem_mem hi)
    rw [exc, List.getD_eq_getElem _ _ hi] at h1
    exact ⟨by omega, hP, hQ⟩
  have odd : ∀ (i : ℕ) (hi : i < l.length), i % 2 = 1 →
      l[i] = 2 + stR M i ∧ stR M i ≤ 1 ∧ stay M i ∧ move M i := by
    intro i hi he
    obtain ⟨hP, hQ, hx⟩ := (hpat i hi).2.2 he
    rw [exc, List.getD_eq_getElem _ _ hi] at hx
    exact ⟨by omega, stR_le hu i, hP, hQ⟩
  have hfst : ∀ B : Bar l, B.1.1 % 2 = 1 → IsFst B → (B, true) ∉ M := by
    rintro ⟨i, j⟩ hi hj h1
    obtain ⟨_, _, ⟨⟨i', k⟩, e, h2⟩, _⟩ := odd i.1 i.2 hi
    obtain rfl : i' = i := Fin.ext e
    have hj : j.1 = 0 := hj
    rcases Nat.eq_zero_or_pos k.1 with hk | hk
    · exact h2 (by rwa [show k = j from Fin.ext (by omega)])
    · exact h2 (hd _ (up_row hu (show j < k from by rw [Fin.lt_def]; omega) h1))
  have hlst : ∀ B : Bar l, B.1.1 % 2 = 1 → IsLst B → (B, false) ∈ M := by
    rintro ⟨i, j⟩ hi hj
    obtain ⟨_, _, _, ⟨⟨i', k⟩, e, h2⟩⟩ := odd i.1 i.2 hi
    obtain rfl : i' = i := Fin.ext e
    have hj : j.1 + 1 = l[i'.1]'i'.2 := hj
    have := k.2
    rcases Nat.lt_or_ge k.1 j.1 with hk | hk
    · exact up_row hu (show k < j from hk) (hd _ h2)
    · rwa [show j = k from Fin.ext (by omega)]
  have hmid : ∀ B : Bar l, B.1.1 % 2 = 1 → ¬ IsFst B → ¬ IsLst B →
      (B, false) ∉ M ∧ (B, true) ∈ M := by
    intro B hi h1 h2
    obtain ⟨e1, e2, _, _⟩ := odd B.1.1 B.1.2 hi
    have hB := B.2.2
    have h1 : B.2.1 ≠ 0 := h1
    have h2 : B.2.1 + 1 ≠ l[B.1.1]'B.1.2 := h2
    have h3 : 0 < stR M B.1.1 := by omega
    obtain ⟨B', hB'⟩ := Finset.card_pos.1 h3
    obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hB'
    have h4 := (Finset.mem_filter.1 h4).2
    have n1 : B'.2.1 ≠ 0 := fun h => hfst B' (by omega) h h4.2
    have n2 : B'.2.1 + 1 ≠ l[B'.1.1]'B'.1.2 := fun h => h4.1 (hlst B' (by omega) h)
    obtain ⟨i, j⟩ := B; obtain ⟨i', k⟩ := B'
    obtain rfl : i' = i := Fin.ext h5
    have := k.2
    have : k = j := Fin.ext (by simp only at *; omega)
    rwa [this] at h4
  have hM : ∀ x, x ∈ M ↔ Mst x := by
    rintro ⟨B, z⟩
    unfold Mst
    by_cases he : B.1.1 % 2 = 0
    · obtain ⟨_, hP, hQ⟩ := even B.1.1 B.1.2 he
      rw [ite_eq_left he]
      cases z
      · simp only [Bool.false_eq_true, iff_false]; exact fun h => hQ ⟨B, rfl, h⟩
      · simp only [iff_true]; by_contra h; exact hP ⟨B, rfl, h⟩
    · have ho : B.1.1 % 2 = 1 := by omega
      rw [ite_eq_right he]
      by_cases h1 : IsLst B
      · have := hlst B ho h1
        cases z
        · simp [this, h1]
        · simp [hd _ this, h1]
      · by_cases h2 : IsFst B
        · have := hfst B ho h2
          cases z
          · simp only [h1, h2, not_true, and_false, or_false, iff_false]
            exact fun h => this (hd _ h)
          · simp [this, h1, h2]
        · obtain ⟨h3, h4⟩ := hmid B ho h2 h1
          cases z
          · simp [h3, h1]
          · simp [h4, h2]
  refine ⟨⟨hodd, fun i hi => ⟨fun he => (even i hi he).1, fun he => ?_⟩⟩, hM, ?_⟩
  · obtain ⟨e1, e2, _⟩ := odd i hi he; omega
  -- the contacts
  have single : ∀ B B' : Bar l, B.1.1 = B'.1.1 → B.1.1 % 2 = 0 → B = B' := by
    rintro ⟨i, j⟩ ⟨i', k⟩ h he
    obtain rfl : i = i' := Fin.ext h
    have := (even i.1 i.2 he).1
    have := j.2; have := k.2
    rw [show j = k from Fin.ext (by omega)]
  have same : ∀ B B' : Bar l, B.1.1 = B'.1.1 →
      (IsFst B ∧ IsFst B' ∨ IsLst B ∧ IsLst B') → B = B' := by
    rintro ⟨i, j⟩ ⟨i', k⟩ h he
    obtain rfl : i = i' := Fin.ext h
    have : j = k := Fin.ext (by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1 : j.1 = 0 := h1; have h2 : k.1 = 0 := h2; omega
      · have h1 : j.1 + 1 = l[i.1]'i.2 := h1; have h2 : k.1 + 1 = l[i.1]'i.2 := h2; omega)
    rw [this]
  have staysE : ∀ x : Co l, x ∉ M → x.1.1.1 % 2 = 0 → x.2 = false := fun x h he => by
    rw [hM, Mst, ite_eq_left he] at h; simpa using h
  have movesE : ∀ x : Co l, x ∈ M → x.1.1.1 % 2 = 0 → x.2 = true := fun x h he => by
    rwa [hM, Mst, ite_eq_left he] at h
  have staysO : ∀ x : Co l, x ∉ M → x.1.1.1 % 2 = 1 → x.2 = true → IsFst x.1 := fun x h he hz => by
    rw [hM, Mst, ite_eq_right (by omega)] at h; push Not at h; exact h.2 hz
  have movesO : ∀ x : Co l, x ∈ M → x.1.1.1 % 2 = 1 → x.2 = false → IsLst x.1 := fun x h he hz => by
    rw [hM, Mst, ite_eq_right (by omega)] at h; simpa [hz] using h
  have orient : ∀ B B' : Bar l, bg E B B' → B.1.1 + 1 = B'.1.1 → (B, B') ∈ E := fun B B' h h' =>
    h.resolve_right fun h => by have := (Finset.mem_filter.1 (hE h)).2; simp only at this; omega
  have flipT : ∀ {a b : Bool}, a ≠ b → a = false → b = true := by decide
  have flipF : ∀ {a b : Bool}, a ≠ b → a = true → b = false := by decide
  rintro ⟨B, B'⟩ hp h1 h2
  have hrow : B.1.1 + 1 = B'.1.1 := (Finset.mem_filter.1 hp).2
  obtain ⟨⟨a, ha, ha'⟩, ⟨c, hc1, hc'⟩⟩ := (hpat B.1.1 B.1.2).1
  obtain ⟨⟨b, hb, hb'⟩, ⟨d, hd1, hd'⟩⟩ := (hpat B'.1.1 B'.1.2).1
  obtain ⟨x, hx, y, hy, e1, e2, hxy, hne⟩ := link_rows hE hc.2.2.2 (i := B.1.1)
    ⟨a, ha', by omega⟩ ⟨b, hb', by omega⟩
  obtain ⟨x', hx', y', hy', e1', e2', hxy', hne'⟩ := link_rows hE hc.2.2.1 (i := B.1.1)
    ⟨c, hc', by omega⟩ ⟨d, hd', by omega⟩
  have hx : x ∉ M := hx
  have hy : y ∉ M := hy
  have o1 := orient _ _ hxy (by omega); have o2 := orient _ _ hxy' (by omega)
  simp only at h1 h2
  rcases Nat.mod_two_eq_zero_or_one B.1.1 with he | he
  · rcases h1 he with h | h
    · have hz := flipT hne (staysE x hx (by omega))
      rwa [single x.1 B (by omega) (by omega),
        same y.1 B' (by omega) (Or.inl ⟨staysO y hy (by omega) hz, h⟩)] at o1
    · have hz := flipF hne' (movesE x' hx' (by omega))
      rwa [single x'.1 B (by omega) (by omega),
        same y'.1 B' (by omega) (Or.inr ⟨movesO y' hy' (by omega) hz, h⟩)] at o2
  · rcases h2 he with h | h
    · have hz := flipT hne.symm (staysE y hy (by omega))
      rwa [single y.1 B' (by omega) (by omega),
        same x.1 B (by omega) (Or.inl ⟨staysO x hx (by omega) hz, h⟩)] at o1
    · have hz := flipF hne'.symm (movesE y' hy' (by omega))
      rwa [single y'.1 B' (by omega) (by omega),
        same x'.1 B (by omega) (Or.inr ⟨movesO x' hx' (by omega) hz, h⟩)] at o2

end Gaps
