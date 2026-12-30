import Gaps.Rows
import Gaps.Loops

/-!
# Segments as sets of cells

The words of columns of Proposition A and the sets of cells of Proposition B describe the same
objects: `segEquiv` is a bijection that preserves the number of cells and all row lengths.
-/

namespace Gaps

section
variable {R : ℕ}

/-- The cells of a word, with column `0` placed at column `t`. -/
def toSet (w : List (Finset (Fin R))) (t : ℤ) : Finset Cell :=
  ((Finset.range w.length).sigma fun c => w.getD c ∅).image fun x => (((x.2 : ℕ) : ℤ), (x.1 : ℤ) + t)

theorem mem_toSet {w : List (Finset (Fin R))} {t : ℤ} {x : Cell} :
    x ∈ toSet w t ↔ ∃ (r : Fin R) (c : ℕ), (r, c) ∈ cells w ∧ x = (((r : ℕ) : ℤ), (c : ℤ) + t) := by
  simp only [toSet, Finset.mem_image, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨⟨c, r⟩, ⟨_, h⟩, rfl⟩; exact ⟨r, c, h, rfl⟩
  · rintro ⟨r, c, h, rfl⟩; exact ⟨⟨c, r⟩, ⟨lt_of_mem_cells h, h⟩, rfl⟩

theorem mem_toSet' {w : List (Finset (Fin R))} {t : ℤ} {r : Fin R} {c : ℕ} :
    (((r : ℕ) : ℤ), (c : ℤ) + t) ∈ toSet w t ↔ (r, c) ∈ cells w := by
  rw [mem_toSet]
  constructor
  · rintro ⟨r', c', h, e⟩
    have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e
    simp only [Nat.cast_inj, add_left_inj] at h1 h2
    rwa [Fin.ext h1, h2]
  · intro h; exact ⟨r, c, h, rfl⟩

theorem sum_range_getD (g : Finset (Fin R) → ℕ) (w : List (Finset (Fin R))) :
    ∑ c ∈ Finset.range w.length, g (w.getD c ∅) = (w.map g).sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

theorem card_toSet (w : List (Finset (Fin R))) (t : ℤ) :
    (toSet w t).card = (w.map Finset.card).sum := by
  rw [toSet, Finset.card_image_of_injective, Finset.card_sigma, sum_range_getD Finset.card]
  rintro ⟨c, r⟩ ⟨c', r'⟩ h
  simp only [Prod.mk.injEq, Nat.cast_inj, add_left_inj] at h
  obtain ⟨h1, h2⟩ := h
  subst h2; rw [Fin.ext h1]

theorem card_row_toSet (w : List (Finset (Fin R))) (t : ℤ) (r : Fin R) :
    (row (toSet w t) ((r : ℕ) : ℤ)).card = (w.map fun B => if r ∈ B then 1 else 0).sum := by
  rw [← sum_range_getD (fun B => if r ∈ B then 1 else 0), ← Finset.card_filter]
  symm
  refine Finset.card_bij (fun c _ => (c : ℤ) + t) (fun c hc => ?_)
    (fun a _ b _ h => by simpa using h) (fun d hd => ?_)
  · rw [mem_row]; exact mem_toSet'.2 (Finset.mem_filter.1 hc).2
  · rw [mem_row, mem_toSet] at hd
    obtain ⟨r', c, h, e⟩ := hd
    have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e
    simp only [Nat.cast_inj] at h1 h2
    rw [← Fin.ext h1] at h
    exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_mem_cells h), h⟩, h2.symm⟩

theorem nb_toSet (w : List (Finset (Fin R))) (t : ℤ) (r : Fin R) :
    nb (row (toSet w t) ((r : ℕ) : ℤ)) = bars w r := by
  classical
  unfold nb bars
  symm
  refine Finset.card_bij (fun c _ => (c : ℤ) + t) (fun c hc => ?_)
    (fun a _ b _ h => by simpa using h) (fun d hd => ?_)
  · rw [Finset.mem_filter] at hc ⊢
    refine ⟨mem_row.2 (mem_toSet'.2 hc.2.1), fun h => ?_⟩
    rw [mem_row, mem_toSet] at h
    obtain ⟨r', c', h, e⟩ := h
    have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e
    simp only [Nat.cast_inj] at h1 h2
    rw [← Fin.ext h1] at h
    exact hc.2.2 c' (by omega) h
  · rw [Finset.mem_filter] at hd
    obtain ⟨hd1, hd2⟩ := hd
    rw [mem_row, mem_toSet] at hd1
    obtain ⟨r', c, h, e⟩ := hd1
    have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e
    simp only [Nat.cast_inj] at h1 h2
    rw [← Fin.ext h1] at h
    refine ⟨c, Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_mem_cells h), h, ?_⟩, h2.symm⟩
    rintro i hi h'
    apply hd2
    rw [mem_row, show d - 1 = (i : ℤ) + t by omega]
    exact mem_toSet'.2 h'

theorem connected_toSet {w : List (Finset (Fin R))} (t : ℤ) (h : Connected Adj (cells w)) :
    Connected Adj2 (toSet w t : Set Cell) := by
  have key : ∀ x y : Fin R × ℕ, Conn Adj (cells w) x y →
      Conn Adj2 (toSet w t : Set Cell) (((x.1 : ℕ) : ℤ), (x.2 : ℤ) + t)
        (((y.1 : ℕ) : ℤ), (y.2 : ℤ) + t) := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail y z _ hyz ih =>
      obtain ⟨h1, h2, h3⟩ := hyz
      refine ih.trans (.single (mem_toSet'.2 h1) (mem_toSet'.2 h2) ?_)
      rcases h3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨by simp only [a], by simp only; omega⟩
      · exact Or.inr ⟨by simp only [a], by simp only; omega⟩
  intro x hx y hy
  obtain ⟨r, c, hc, rfl⟩ := mem_toSet.1 (Finset.mem_coe.1 hx)
  obtain ⟨r', c', hc', rfl⟩ := mem_toSet.1 (Finset.mem_coe.1 hy)
  exact key _ _ (h _ hc _ hc')

theorem connected_of_toSet {w : List (Finset (Fin R))} {t : ℤ}
    (h : Connected Adj2 (toSet w t : Set Cell)) : Connected Adj (cells w) := by
  rintro ⟨r, c⟩ hx ⟨r', c'⟩ hy
  have key : ∀ z, Conn Adj2 (toSet w t : Set Cell) (((r : ℕ) : ℤ), (c : ℤ) + t) z →
      ∃ y : Fin R × ℕ, z = (((y.1 : ℕ) : ℤ), (y.2 : ℤ) + t) ∧ Conn Adj (cells w) (r, c) y := by
    intro z hz
    induction hz with
    | refl => exact ⟨(r, c), rfl, .refl⟩
    | @tail y z _ hyz ih =>
      obtain ⟨u, rfl, hu⟩ := ih
      obtain ⟨h1, h2, h3⟩ := hyz
      obtain ⟨a, b, hab, rfl⟩ := mem_toSet.1 (Finset.mem_coe.1 h2)
      refine ⟨(a, b), rfl, hu.trans (.single (mem_toSet'.1 h1) hab ?_)⟩
      rcases h3 with ⟨e, f⟩ | ⟨e, f⟩
      · simp only at e f; exact Or.inl ⟨Fin.ext (by simp only; omega), by simp only; omega⟩
      · simp only at e f; exact Or.inr ⟨by simp only; omega, by simp only; omega⟩
  obtain ⟨y, e, hc⟩ := key _ (h _ (mem_toSet'.2 hx) _ (mem_toSet'.2 hy))
  have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e
  simp only [Nat.cast_inj, add_left_inj] at h1 h2
  have : y = (r', c') := Prod.ext (Fin.ext h1.symm) h2.symm
  rwa [this] at hc

/-- Words with nonempty columns are determined by their cells. -/
theorem toSet_inj {w w' : List (Finset (Fin R))} {t t' : ℤ} (hw : ∀ B ∈ w, B.Nonempty)
    (hw' : ∀ B ∈ w', B.Nonempty) (hne : w ≠ []) (hne' : w' ≠ []) (h : toSet w t = toSet w' t') :
    w = w' ∧ t = t' := by
  have ht : ∀ {w w' : List (Finset (Fin R))} {t t' : ℤ}, (∀ B ∈ w, B.Nonempty) → w ≠ [] →
      toSet w t = toSet w' t' → t' ≤ t := by
    intro w w' t t' hw hne h
    obtain ⟨B, u, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨r, hr⟩ := hw B (by simp)
    have h0 : (r, 0) ∈ cells (B :: u) := by simpa [cells] using hr
    have := mem_toSet' (t := t).2 h0
    rw [h] at this
    obtain ⟨_, c, _, e⟩ := mem_toSet.1 this
    have := congrArg Prod.snd e
    simp only at this; omega
  have e := le_antisymm (ht hw' hne' h.symm) (ht hw hne h)
  subst e
  have hc : ∀ x : Fin R × ℕ, x ∈ cells w ↔ x ∈ cells w' := fun x => by
    rw [← mem_toSet' (t := t), h, mem_toSet']
  have hl : ∀ {w w' : List (Finset (Fin R))}, (∀ B ∈ w, B.Nonempty) →
      (∀ x : Fin R × ℕ, x ∈ cells w → x ∈ cells w') → w.length ≤ w'.length := by
    intro w w' hw hc
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr⟩ := hw _ (List.getElem_mem hlt)
    have : (r, w'.length) ∈ cells w := by
      simp only [cells, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hlt]; exact hr
    exact absurd (lt_of_mem_cells (hc _ this)) (lt_irrefl _)
  have hlen := le_antisymm (hl hw fun x => (hc x).1) (hl hw' fun x => (hc x).2)
  refine ⟨List.ext_getElem hlen fun i h1 h2 => ?_, rfl⟩
  ext r
  have := hc (r, i)
  simpa only [cells, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]
    using this

end

/-! ### The bijection -/

variable {l : List ℕ}

/-- The shape as a function on rows. -/
def shapeFn (l : List ℕ) : Fin l.length → ℕ := fun i => l[i]

/-- The set of a word, moved so that row `0` starts in column `0`. -/
def segSet (w : List (Finset (Fin l.length))) : Finset Cell :=
  toSet w (-lo (row (toSet w 0) 0))

theorem segSet_shape (hne : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) {w : List (Finset (Fin l.length))}
    (h : IsSegment (shapeFn l) w) : Shape (segSet w) l := by
  have hR : 0 < l.length := List.length_pos_iff.2 hne
  have hrow0 : (row (toSet w 0) 0).Nonempty := by
    apply nb_pos
    have := nb_toSet w 0 ⟨0, hR⟩
    simp only [Nat.cast_zero] at this
    rw [this, h.2.2]
    exact hpos _ (List.getElem_mem hR)
  have hshift : ∀ c : ℤ, ∀ t, (0, c) ∈ toSet w t ↔ (0, c - t) ∈ toSet w 0 := by
    intro c t
    rw [mem_toSet, mem_toSet]
    refine exists_congr fun r => exists_congr fun d => and_congr_right fun _ => ?_
    simp only [Prod.mk.injEq]
    refine and_congr_right fun _ => ?_
    omega
  have hlo : lo (row (toSet w 0) 0) = (row (toSet w 0) 0).min' hrow0 := by
    rw [lo, dite_eq_left hrow0]
  refine ⟨hne, hpos, fun x hx => ?_, fun i hi => ?_, connected_toSet _ h.2.1, ?_, fun c hc => ?_⟩
  · obtain ⟨r, c, _, rfl⟩ := mem_toSet.1 hx
    have := r.2; simp only; omega
  · rw [segSet, nb_toSet w _ ⟨i, hi⟩, h.2.2]; rfl
  · rw [segSet, hshift, zero_sub, neg_neg, hlo]
    exact mem_row.1 (Finset.min'_mem _ hrow0)
  · rw [segSet, hshift] at hc
    have := Finset.min'_le _ _ (mem_row.2 hc)
    rw [← hlo] at this; omega

theorem segSet_surj {S : Finset Cell} (h : Shape S l) :
    ∃ w : List (Finset (Fin l.length)), w ≠ [] ∧ IsSegment (shapeFn l) w ∧ segSet w = S := by
  classical
  have hSne : S.Nonempty := ⟨_, h.anch.1⟩
  have hCne : (S.image Prod.snd).Nonempty := hSne.image _
  set a := (S.image Prod.snd).min' hCne with ha
  set z := (S.image Prod.snd).max' hCne with hz
  have hmin : ∀ x ∈ S, a ≤ x.2 := fun x hx => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  have hmax : ∀ x ∈ S, x.2 ≤ z := fun x hx => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨u, hu, hua⟩ := Finset.mem_image.1 (Finset.min'_mem _ hCne)
  obtain ⟨v, hv, hvz⟩ := Finset.mem_image.1 (Finset.max'_mem _ hCne)
  rw [← ha] at hua; rw [← hz] at hvz
  have haz : a ≤ z := by have := hmax u hu; omega
  let col : ℕ → Finset (Fin l.length) := fun c =>
    Finset.univ.filter fun r => (((r : ℕ) : ℤ), a + c) ∈ S
  let w := (List.range (z - a + 1).toNat).map col
  have hlen : w.length = (z - a + 1).toNat := by simp [w]
  have hcells : ∀ (r : Fin l.length) (c : ℕ), (r, c) ∈ cells w ↔ (((r : ℕ) : ℤ), a + c) ∈ S := by
    intro r c
    by_cases hc : c < w.length
    · simp only [cells, Set.mem_ofPred_eq, List.getD_eq_getElem _ _ hc]
      simp [w, col]
    · constructor
      · intro h'; exact absurd (lt_of_mem_cells h') hc
      · intro h'; have := hmax _ h'; simp only at this; omega
  have hset : toSet w a = S := by
    ext ⟨r, c⟩
    rw [mem_toSet]
    constructor
    · rintro ⟨r', c', h1, e⟩
      rw [e, add_comm]; exact (hcells _ _).1 h1
    · intro h'
      have h1 := h.rows _ h'; have h2 := hmin _ h'
      simp only at h1 h2
      refine ⟨⟨r.toNat, by omega⟩, (c - a).toNat, (hcells _ _).2 ?_, ?_⟩
      · simp only
        rwa [show ((r.toNat : ℕ) : ℤ) = r by omega, show a + ((c - a).toNat : ℤ) = c by omega]
      · refine Prod.ext ?_ ?_ <;> simp only <;> omega
  have hne : w ≠ [] := by
    rw [← List.length_pos_iff, hlen]; omega
  have hcol : ∀ B ∈ w, B.Nonempty := by
    intro B hB
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hB
    rw [List.mem_range] at hc
    suffices ∃ x ∈ S, x.2 = a + c by
      obtain ⟨x, hx, hxc⟩ := this
      have h1 := h.rows x hx
      refine ⟨⟨x.1.toNat, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      simp only
      rw [show ((x.1.toNat : ℕ) : ℤ) = x.1 by omega, ← hxc]; exact hx
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · exact ⟨u, hu, by rw [hua]; simp⟩
    · obtain ⟨s, _, hs1, t, ht, ht1, hst⟩ := exists_crossing (P := {x : Cell | x.2 < a + c})
        h.conn (x := u) (y := v) hu (by simp only [Set.mem_ofPred_eq]; omega) hv
        (by simp only [Set.mem_ofPred_eq]; omega)
      simp only [Set.mem_ofPred_eq] at hs1 ht1
      exact ⟨t, ht, by unfold Adj2 at hst; omega⟩
  have hseg : IsSegment (shapeFn l) w := by
    refine ⟨hcol, connected_of_toSet (t := a) (by rw [hset]; exact h.conn), fun r => ?_⟩
    rw [← nb_toSet w a r, hset]; exact h.bars r r.2
  refine ⟨w, hne, hseg, ?_⟩
  -- both sets are translates of each other with the same anchor
  have hsh := segSet_shape h.ne h.pos hseg
  have hmove : ∀ (t t' : ℤ) (x : Cell), x ∈ toSet w t ↔ (x.1, x.2 - t + t') ∈ toSet w t' := by
    intro t t' x
    rw [mem_toSet, mem_toSet]
    refine exists_congr fun r => exists_congr fun d => and_congr_right fun _ => ?_
    rw [Prod.ext_iff, Prod.ext_iff]
    refine and_congr_right fun _ => ?_
    simp only; omega
  set t := -lo (row (toSet w 0) 0)
  have e : t = a := by
    have h1 := (hmove a t (0, 0)).1 (by rw [hset]; exact h.anch.1)
    have h2 := (hmove t a (0, 0)).1 hsh.anch.1
    rw [hset] at h2
    have h3 := h.anch.2 _ h2
    have h4 := hsh.anch.2 _ h1
    omega
  rw [segSet, ← hset]; congr 1

/-- Segments of shape `l`, as words and as sets of cells. -/
noncomputable def segEquiv (hne : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) :
    Seg (shapeFn l) ≃ {S : Finset Cell // Shape S l} :=
  Equiv.ofBijective (fun σ => ⟨segSet (σ.1.map Subtype.val), segSet_shape hne hpos σ.2.2⟩) (by
    constructor
    · intro σ σ' h
      have h := congrArg Subtype.val h
      have := (toSet_inj σ.2.2.1 σ'.2.2.1 
        (fun h => σ.2.1 (List.map_eq_nil_iff.1 h)) (fun h => σ'.2.1 (List.map_eq_nil_iff.1 h)) h).1
      exact Subtype.ext (List.map_injective_iff.2 Subtype.val_injective this)
    · rintro ⟨S, hS⟩
      obtain ⟨w, h1, h2, h3⟩ := segSet_surj hS
      refine ⟨⟨w.attachWith (fun B => B.Nonempty) h2.1, ?_, ?_⟩, Subtype.ext ?_⟩
      · simpa using h1
      · simpa using h2
      · simpa using h3)

theorem graded_shape (l : List ℕ) : Graded fun S : {S : Finset Cell // Shape S l} => S.1.card := by
  by_cases h : l ≠ [] ∧ ∀ a ∈ l, 1 ≤ a
  · have := (graded_seg (shapeFn l)).comp_injective (segEquiv h.1 h.2).symm.injective
    intro n
    convert this n using 3 with S
    have e := card_toSet (((segEquiv h.1 h.2).symm S).1.map Subtype.val)
      (-lo (row (toSet (((segEquiv h.1 h.2).symm S).1.map Subtype.val) 0) 0))
    have e' : (segEquiv h.1 h.2 ((segEquiv h.1 h.2).symm S)).1 = S.1 := by
      rw [Equiv.apply_symm_apply]
    change (segSet _).card = _ at e
    change segSet _ = _ at e'
    rw [e'] at e
    show S.1.card = n ↔ _ = n
    rw [e, List.map_map]; rfl
  · intro n
    have : IsEmpty {S : Finset Cell // Shape S l} := ⟨fun S => h ⟨S.2.ne, S.2.pos⟩⟩
    exact Set.toFinite _

/-- **Proposition A for sets of cells.** The moments of the top and bottom row lengths. -/
theorem shape_moments (hne : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) :
    let G := GF fun S : {S : Finset Cell // Shape S l} => S.1.card
    let top := fun S : {S : Finset Cell // Shape S l} => ((row S.1 0).card : ℤ)
    let bot := fun S : {S : Finset Cell // Shape S l} =>
      ((row S.1 ((l.length - 1 : ℕ) : ℤ)).card : ℤ)
    Adm l.length 0 (G fun _ => 1) ∧ Adm l.length 0 (G top) ∧ Adm l.length 0 (G bot) ∧
      Adm l.length 0 (G fun S => top S * bot S) := by
  classical
  have hR : 0 < l.length := List.length_pos_iff.2 hne
  have h := segment_moments (shapeFn l) (fun r => hpos _ (List.getElem_mem r.2)) ⟨0, hR⟩
    ⟨l.length - 1, by omega⟩
  have hc : ∀ σ, ((segEquiv hne hpos) σ).1.card = size σ.1 := fun σ => by
    change (segSet _).card = _
    rw [segSet, card_toSet, List.map_map]; rfl
  have hr : ∀ σ (r : Fin l.length),
      (row ((segEquiv hne hpos) σ).1 ((r : ℕ) : ℤ)).card = rowLen r σ.1 := fun σ r => by
    change (row (segSet _) _).card = _
    rw [segSet, card_row_toSet, List.map_map]; rfl
  have h0 : ∀ σ, (row ((segEquiv hne hpos) σ).1 0).card = rowLen ⟨0, hR⟩ σ.1 := fun σ => by
    simpa using hr σ ⟨0, hR⟩
  have h1 : ∀ σ, (row ((segEquiv hne hpos) σ).1 ((l.length - 1 : ℕ) : ℤ)).card
      = rowLen ⟨l.length - 1, by omega⟩ σ.1 := fun σ => hr σ ⟨l.length - 1, by omega⟩
  have tr : ∀ (f : Seg (shapeFn l) → ℤ) (g : {S : Finset Cell // Shape S l} → ℤ),
      (∀ σ, g (segEquiv hne hpos σ) = f σ) →
      GF (fun σ : Seg (shapeFn l) => size σ.1) f
        = GF (fun S : {S : Finset Cell // Shape S l} => S.1.card) g := fun f g hfg =>
    GF_equiv (graded_seg _) (segEquiv hne hpos) hc hfg
  intro G top bot
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h.1; rwa [tr _ (fun _ => 1) (fun _ => rfl)] at this
  · have := h.2.1; rwa [tr _ top (fun σ => by simp only [top, h0])] at this
  · have := h.2.2.1; rwa [tr _ bot (fun σ => by simp only [bot, h1])] at this
  · have := h.2.2.2
    rwa [tr _ (fun S => top S * bot S) (fun σ => by simp only [top, bot, h0, h1])] at this

end Gaps
