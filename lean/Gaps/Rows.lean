import Gaps.Automaton

/-!
# Proposition B, step 1: cutting and gluing

Finite sets of cells `(row, column)` in `ℤ × ℤ`. `Shape S l` says that `S` is connected, has rows
`0, …, l.length - 1`, has `l[i]` bars in row `i`, and that the first cell of row `0` is in
column `0` (which picks one set from each translation class).
-/

namespace Gaps

/-! ### Connectedness: parts and unions -/

section Generic
variable {α : Type*} {A : α → α → Prop} {S P Q G : Set α}

/-- A part of a connected set is connected if everything that touches the outside lies in a
"gate" whose points are joined inside the part. -/
theorem connected_part (hS : Connected A S) (hPS : P ⊆ S)
    (hgate : ∀ x ∈ P, ∀ y ∈ S, y ∉ P → (A x y ∨ A y x) → x ∈ G)
    (hG : ∀ x ∈ G, ∀ y ∈ G, Conn A P x y) : Connected A P := by
  intro x hx y hy
  have key : ∀ z, Conn A S x z →
      (z ∈ P → Conn A P x z) ∧ (z ∉ P → ∃ g ∈ G, Conn A P x g) := by
    intro z hz
    induction hz with
    | refl => exact ⟨fun _ => .refl, fun h => absurd hx h⟩
    | @tail z w _ hzw ih =>
      obtain ⟨hzS, hwS, hadj⟩ := hzw
      by_cases hz : z ∈ P <;> by_cases hw : w ∈ P
      · exact ⟨fun _ => (ih.1 hz).trans (.single hz hw hadj), fun h => absurd hw h⟩
      · exact ⟨fun h => absurd h hw, fun _ => ⟨z, hgate z hz w hwS hw (Or.inl hadj), ih.1 hz⟩⟩
      · obtain ⟨g, hg, hc⟩ := ih.2 hz
        exact ⟨fun _ => hc.trans (hG g hg w (hgate w hw z hzS hz (Or.inr hadj))),
          fun h => absurd hw h⟩
      · exact ⟨fun h => absurd h hw, fun _ => ih.2 hz⟩
  exact (key y (hS x (hPS hx) y (hPS hy))).1 hy

theorem connected_glue (hA : ∀ x y, A x y → A y x) (hP : Connected A P) (hQ : Connected A Q)
    {p q : α} (hp : p ∈ P) (hq : q ∈ Q) (h : A p q) : Connected A (P ∪ Q) := by
  have hPu : P ⊆ P ∪ Q := Set.subset_union_left
  have hQu : Q ⊆ P ∪ Q := Set.subset_union_right
  have hpq : Conn A (P ∪ Q) p q := .single (hPu hp) (hQu hq) h
  have key : ∀ x ∈ P ∪ Q, Conn A (P ∪ Q) x p := by
    rintro x (hx | hx)
    · exact (hP x hx p hp).mono hPu
    · exact ((hQ x hx q hq).mono hQu).trans (hpq.symm hA)
  exact fun x hx y hy => (key x hx).trans ((key y hy).symm hA)

theorem exists_crossing (hS : Connected A S) {x y : α} (hx : x ∈ S) (hxP : x ∈ P) (hy : y ∈ S)
    (hyP : y ∉ P) : ∃ u ∈ S, u ∈ P ∧ ∃ v ∈ S, v ∉ P ∧ A u v := by
  by_contra hno
  push Not at hno
  have key : ∀ z, Conn A S x z → z ∈ P := by
    intro z hz
    induction hz with
    | refl => exact hxP
    | @tail z w _ hzw ih => by_contra hw; exact hno z hzw.1 ih w hzw.2.1 hw hzw.2.2
  exact hyP (key y (hS x hx y hy))

end Generic

/-! ### Rows -/

/-- `(row, column)`. -/
abbrev Cell := ℤ × ℤ

/-- Two cells of the grid share an edge. -/
def Adj2 (x y : Cell) : Prop :=
  (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) ∨ (x.2 = y.2 ∧ (x.1 + 1 = y.1 ∨ y.1 + 1 = x.1))

theorem Adj2.symm (x y : Cell) (h : Adj2 x y) : Adj2 y x := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a.symm, b.symm⟩
  · exact Or.inr ⟨a.symm, b.symm⟩

/-- The columns filled in row `r`. -/
def row (S : Finset Cell) (r : ℤ) : Finset ℤ := (S.filter fun x => x.1 = r).image Prod.snd

@[simp] theorem mem_row {S : Finset Cell} {r c : ℤ} : c ∈ row S r ↔ (r, c) ∈ S := by
  simp [row]

/-- The number of bars of a row: cells whose left neighbour is missing. -/
def nb (T : Finset ℤ) : ℕ := (T.filter fun c => c - 1 ∉ T).card

theorem nb_congr {T T' : Finset ℤ} (t : ℤ) (h : ∀ c, c ∈ T ↔ c + t ∈ T') : nb T = nb T' := by
  unfold nb
  refine Finset.card_bij (fun c _ => c + t) (fun c hc => ?_) (fun a _ b _ hab => by simpa using hab)
    (fun d hd => ⟨d - t, ?_, by ring⟩)
  · rw [Finset.mem_filter] at hc ⊢
    refine ⟨(h c).1 hc.1, fun h' => hc.2 ((h _).2 ?_)⟩
    rwa [show c - 1 + t = c + t - 1 by ring]
  · rw [Finset.mem_filter] at hd ⊢
    refine ⟨(h _).2 (by simpa using hd.1), fun h' => hd.2 ?_⟩
    have := (h _).1 h'
    rwa [show d - t - 1 + t = d - 1 by ring] at this

theorem card_congr_shift {T T' : Finset ℤ} (t : ℤ) (h : ∀ c, c ∈ T ↔ c + t ∈ T') :
    T.card = T'.card :=
  Finset.card_bij (fun c _ => c + t) (fun c hc => (h c).1 hc) (fun a _ b _ hab => by simpa using hab)
    (fun d hd => ⟨d - t, (h _).2 (by simpa using hd), by ring⟩)

theorem nb_pos {T : Finset ℤ} (h : 1 ≤ nb T) : T.Nonempty := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one h)
  exact ⟨c, (Finset.mem_filter.1 hc).1⟩

/-- A row with one bar is an interval. -/
theorem eq_Ico_of_nb {T : Finset ℤ} (h : nb T = 1) :
    ∃ p : ℤ, 1 ≤ T.card ∧ T = Finset.Ico p (p + T.card) := by
  have hne := nb_pos (le_of_eq h.symm)
  obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h
  have hst : ∀ c ∈ T, c - 1 ∉ T → c = s := fun c hc hc' => by
    have : c ∈ T.filter fun c => c - 1 ∉ T := Finset.mem_filter.2 ⟨hc, hc'⟩
    rw [hs] at this; exact Finset.mem_singleton.1 this
  have hpT := T.min'_mem hne
  set p := T.min' hne with hp
  have hmin : ∀ c ∈ T, p ≤ c := fun c hc => T.min'_le c hc
  have hps : p = s := hst p hpT fun h' => by have := hmin _ h'; omega
  have down : ∀ n : ℕ, ∀ c ∈ T, c - p = n → ∀ d, p ≤ d → d ≤ c → d ∈ T := by
    intro n
    induction n with
    | zero => intro c hc h0 d h1 h2; rwa [show d = c by omega]
    | succ n ih =>
      intro c hc hn d h1 h2
      rcases eq_or_lt_of_le h2 with h2 | h2
      · rwa [h2]
      · have hc1 : c - 1 ∈ T := by
          by_contra h'
          have := hst c hc h'; push_cast at hn; omega
        exact ih (c - 1) hc1 (by push_cast at hn; omega) d h1 (by omega)
  have hqT := T.max'_mem hne
  set q := T.max' hne with hq
  have hT : T = Finset.Ico p (q + 1) := by
    ext d
    rw [Finset.mem_Ico]
    constructor
    · intro hd; have := hmin d hd; have := T.le_max' d hd; omega
    · rintro ⟨h1, h2⟩
      have := hmin q hqT
      exact down (q - p).toNat q hqT (by omega) d h1 (by omega)
  have hpq := hmin q hqT
  have hcard : (T.card : ℤ) = q + 1 - p := by
    rw [hT, Int.card_Ico]; omega
  refine ⟨p, Finset.card_pos.2 hne, ?_⟩
  rw [hcard, show p + (q + 1 - p) = q + 1 by ring]; exact hT

/-- The cells of a single bar are joined inside any set that contains the bar. -/
theorem bar_conn {S : Set Cell} {r p : ℤ} {n : ℕ} (h : ∀ c, p ≤ c → c < p + n → (r, c) ∈ S)
    {c d : ℤ} (hc : p ≤ c ∧ c < p + n) (hd : p ≤ d ∧ d < p + n) : Conn Adj2 S (r, c) (r, d) := by
  have key : ∀ m : ℕ, p + m < p + n → Conn Adj2 S (r, p) (r, p + m) := by
    intro m
    induction m with
    | zero => intro _; simpa using Conn.refl
    | succ m ih =>
      intro hm
      push_cast at hm ⊢
      refine (ih (by omega)).trans (.single (h _ (by omega) (by omega)) (h _ (by omega) (by omega)) ?_)
      exact Or.inl ⟨rfl, Or.inl (by simp; ring)⟩
  have reach : ∀ e, p ≤ e ∧ e < p + n → Conn Adj2 S (r, p) (r, e) := by
    intro e he
    have := key (e - p).toNat (by omega)
    rwa [show p + ((e - p).toNat : ℤ) = e by omega] at this
  exact ((reach c hc).symm Adj2.symm).trans (reach d hd)

/-! ### Translations -/

/-- Move `S` by `a` rows and `b` columns. -/
def tr (a b : ℤ) (S : Finset Cell) : Finset Cell := S.image fun x => (x.1 + a, x.2 + b)

@[simp] theorem mem_tr {a b : ℤ} {S : Finset Cell} {x : Cell} :
    x ∈ tr a b S ↔ (x.1 - a, x.2 - b) ∈ S := by
  rw [tr, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨_, h, by simp⟩

@[simp] theorem card_tr (a b : ℤ) (S : Finset Cell) : (tr a b S).card = S.card := by
  refine Finset.card_image_of_injective _ fun x y h => ?_
  simp only [Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

theorem tr_tr (a b a' b' : ℤ) (S : Finset Cell) : tr a b (tr a' b' S) = tr (a + a') (b + b') S := by
  ext x; simp only [mem_tr]; rw [show x.1 - a - a' = x.1 - (a + a') by ring,
    show x.2 - b - b' = x.2 - (b + b') by ring]

@[simp] theorem tr_zero (S : Finset Cell) : tr 0 0 S = S := by ext x; simp

theorem connected_tr {a b : ℤ} {S : Finset Cell} (h : Connected Adj2 (S : Set Cell)) :
    Connected Adj2 (tr a b S : Set Cell) := by
  have key : ∀ x y, Conn Adj2 (S : Set Cell) x y →
      Conn Adj2 (tr a b S : Set Cell) (x.1 + a, x.2 + b) (y.1 + a, y.2 + b) := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | @tail y z _ hyz ih =>
      obtain ⟨h1, h2, h3⟩ := hyz
      refine ih.trans (.single (by simpa using h1) (by simpa using h2) ?_)
      unfold Adj2 at *; simp only; omega
  intro x hx y hy
  have hx : (x.1 - a, x.2 - b) ∈ S := by simpa using hx
  have hy : (y.1 - a, y.2 - b) ∈ S := by simpa using hy
  simpa using key _ _ (h _ hx _ hy)

theorem row_tr {a b : ℤ} {S : Finset Cell} {r : ℤ} (c : ℤ) :
    c ∈ row S r ↔ c + b ∈ row (tr a b S) (r + a) := by simp

/-! ### Shapes -/

/-- `S` is connected, with rows `0, …, l.length - 1`, `l[i] ≥ 1` bars in row `i`, and leftmost
cell of row `0` in column `0`. -/
structure Shape (S : Finset Cell) (l : List ℕ) : Prop where
  ne : l ≠ []
  pos : ∀ a ∈ l, 1 ≤ a
  rows : ∀ x ∈ S, 0 ≤ x.1 ∧ x.1 < l.length
  bars : ∀ (i : ℕ) (h : i < l.length), nb (row S i) = l[i]
  conn : Connected Adj2 (S : Set Cell)
  anch : (0, 0) ∈ S ∧ ∀ c, (0, c) ∈ S → 0 ≤ c

theorem Shape.row_nonempty {S : Finset Cell} {l : List ℕ} (h : Shape S l) {i : ℕ}
    (hi : i < l.length) : (row S i).Nonempty :=
  nb_pos (by rw [h.bars i hi]; exact h.pos _ (List.getElem_mem hi))

/-- The shape is determined by the set. -/
theorem Shape.unique {S : Finset Cell} {l l' : List ℕ} (h : Shape S l) (h' : Shape S l') :
    l = l' := by
  have aux : ∀ {l l' : List ℕ}, Shape S l → Shape S l' → l.length ≤ l'.length := by
    intro l l' h h'
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc⟩ := h.row_nonempty hlt
    have := (h'.rows _ (mem_row.1 hc)).2
    simp at this
  have hlen := le_antisymm (aux h h') (aux h' h)
  exact List.ext_getElem hlen fun i h1 h2 => by rw [← h.bars i h1, ← h'.bars i h2]

theorem Shape.length_pos {S : Finset Cell} {l : List ℕ} (h : Shape S l) : 0 < l.length :=
  List.length_pos_iff.2 h.ne

/-- The top row, if it is a single bar, is `[0, n)`. -/
theorem Shape.top {S : Finset Cell} {l : List ℕ} (h : Shape S l) (h1 : l.head? = some 1) :
    1 ≤ (row S 0).card ∧ row S 0 = Finset.Ico 0 ((row S 0).card : ℤ) := by
  have hb : nb (row S 0) = 1 := by
    have := h.bars 0 h.length_pos
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h.length_pos] at h1
    simpa [Option.some.inj h1] using this
  obtain ⟨p, h2, h3⟩ := eq_Ico_of_nb hb
  have h4 : (0 : ℤ) ∈ row S 0 := mem_row.2 h.anch.1
  have h5 : p ∈ row S 0 := by rw [h3, Finset.mem_Ico]; omega
  have h6 := h.anch.2 p (mem_row.1 h5)
  rw [h3, Finset.mem_Ico] at h4
  have : p = 0 := by omega
  subst this
  exact ⟨h2, by simpa using h3⟩

/-- The leftmost column of a row (`0` if the row is empty). -/
def lo (T : Finset ℤ) : ℤ := if h : T.Nonempty then T.min' h else 0

theorem lo_Ico {p : ℤ} {n : ℕ} (h : 1 ≤ n) : lo (Finset.Ico p (p + n)) = p := by
  have hne : (Finset.Ico p (p + n)).Nonempty := ⟨p, by rw [Finset.mem_Ico]; omega⟩
  rw [lo, dite_eq_left hne]
  refine le_antisymm (Finset.min'_le _ _ (by rw [Finset.mem_Ico]; omega)) ?_
  exact Finset.le_min' _ _ _ fun y hy => (Finset.mem_Ico.1 hy).1

/-- The last row of a shape that ends in a single bar. -/
theorem Shape.bot {S : Finset Cell} {l : List ℕ} (h : Shape S l) (h1 : l.getLast? = some 1) :
    1 ≤ (row S ((l.length - 1 : ℕ) : ℤ)).card ∧ row S ((l.length - 1 : ℕ) : ℤ)
      = Finset.Ico (lo (row S ((l.length - 1 : ℕ) : ℤ)))
          (lo (row S ((l.length - 1 : ℕ) : ℤ)) + (row S ((l.length - 1 : ℕ) : ℤ)).card) := by
  have hl := h.length_pos
  have hb : nb (row S ((l.length - 1 : ℕ) : ℤ)) = 1 := by
    rw [h.bars _ (by omega)]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h1
    exact Option.some.inj h1
  obtain ⟨p, h2, h3⟩ := eq_Ico_of_nb hb
  have h4 := lo_Ico (p := p) h2
  rw [← h3] at h4
  rw [h4]; exact ⟨h2, h3⟩

/-! ### Gluing and cutting between two single-bar rows -/

/-- Put `S'` under `σ`: `R` rows down, `q` columns across. -/
def glue (R : ℕ) (q : ℤ) (σ S' : Finset Cell) : Finset Cell := σ ∪ tr R q S'

section Glue
variable {σ S' : Finset Cell} {β l' : List ℕ} {q : ℤ}

theorem mem_glue_lt (hσ : ∀ x ∈ σ, x.1 < β.length) (hS : ∀ x ∈ S', 0 ≤ x.1) {x : Cell} :
    (x ∈ glue β.length q σ S' ∧ x.1 < β.length) ↔ x ∈ σ := by
  simp only [glue, Finset.mem_union, mem_tr]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · have := hS _ h; simp only at this; omega
  · intro h; exact ⟨Or.inl h, hσ x h⟩

theorem mem_glue_ge (hσ : ∀ x ∈ σ, x.1 < β.length) (hS : ∀ x ∈ S', 0 ≤ x.1) {x : Cell} :
    (x ∈ glue β.length q σ S' ∧ (β.length : ℤ) ≤ x.1) ↔ x ∈ tr β.length q S' := by
  simp only [glue, Finset.mem_union]
  constructor
  · rintro ⟨h | h, hx⟩
    · have := hσ x h; omega
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    have := hS _ (mem_tr.1 h); simp only at this; omega

theorem card_glue (hσ : ∀ x ∈ σ, x.1 < β.length) (hS : ∀ x ∈ S', 0 ≤ x.1) :
    (glue β.length q σ S').card = σ.card + S'.card := by
  rw [glue, Finset.card_union_of_disjoint, card_tr]
  rw [Finset.disjoint_left]
  intro x h1 h2
  have := hσ x h1; have := hS _ (mem_tr.1 h2); simp only at this; omega

/-- **Gluing.** If the last row of `σ` and the first row of `S'` are single bars that overlap
after the shift, the union is connected and has the joined shape. -/
theorem glue_shape (hσ : Shape σ β) (hS : Shape S' l') (hβ : β.getLast? = some 1)
    (hl : l'.head? = some 1)
    (h1 : lo (row σ ((β.length - 1 : ℕ) : ℤ)) - (row S' 0).card < q)
    (h2 : q < lo (row σ ((β.length - 1 : ℕ) : ℤ)) + (row σ ((β.length - 1 : ℕ) : ℤ)).card) :
    Shape (glue β.length q σ S') (β ++ l') := by
  have hR := hσ.length_pos
  have a1 : ∀ x ∈ σ, x.1 < β.length := fun x hx => (hσ.rows x hx).2
  have a2 : ∀ x ∈ S', 0 ≤ x.1 := fun x hx => (hS.rows x hx).1
  obtain ⟨b1, b2⟩ := hσ.bot hβ
  obtain ⟨t1, t2⟩ := hS.top hl
  set p := lo (row σ ((β.length - 1 : ℕ) : ℤ))
  set n := (row σ ((β.length - 1 : ℕ) : ℤ)).card
  set m := (row S' 0).card
  have rlt : ∀ i : ℕ, i < β.length → row (glue β.length q σ S') i = row σ i := by
    intro i hi; ext c
    rw [mem_row, mem_row, ← mem_glue_lt (β := β) (q := q) a1 a2]
    simp [hi]
  refine ⟨by simp [hσ.ne], ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with h | h
    · exact hσ.pos a h
    · exact hS.pos a h
  · intro x hx
    rw [List.length_append]; push_cast
    rcases Finset.mem_union.1 hx with h | h
    · have := hσ.rows x h; omega
    · have := hS.rows _ (mem_tr.1 h); simp only at this; omega
  · intro i hi
    by_cases h : i < β.length
    · rw [rlt i h, hσ.bars i h, List.getElem_append_left h]
    · rw [List.getElem_append_right (by omega), ← hS.bars]
      symm
      refine nb_congr q fun c => ?_
      rw [mem_row, mem_row]
      have := (mem_glue_ge (β := β) (q := q) a1 a2 (x := ((i : ℤ), c + q)))
      rw [show (((i : ℤ), c + q) ∈ glue β.length q σ S') ↔ (((i : ℤ), c + q) ∈ glue β.length q σ S'
        ∧ (β.length : ℤ) ≤ i) from ⟨fun h' => ⟨h', by omega⟩, fun h' => h'.1⟩, this, mem_tr]
      simp only [add_sub_cancel_right]
      rw [show ((i - β.length : ℕ) : ℤ) = (i : ℤ) - β.length by omega]
  · rw [glue, Finset.coe_union]
    have hc : max p q ∈ row σ ((β.length - 1 : ℕ) : ℤ) := by
      rw [b2, Finset.mem_Ico]; omega
    have hc' : max p q - q ∈ row S' 0 := by rw [t2, Finset.mem_Ico]; omega
    refine connected_glue Adj2.symm hσ.conn (connected_tr hS.conn)
      (p := (((β.length - 1 : ℕ) : ℤ), max p q)) (q := ((β.length : ℤ), max p q))
      (mem_row.1 hc) ?_ (Or.inr ⟨rfl, Or.inl ?_⟩)
    · rw [Finset.mem_coe, mem_tr]; simpa using mem_row.1 hc'
    · simp only; omega
  · refine ⟨Finset.mem_union_left _ hσ.anch.1, fun c hc => hσ.anch.2 c ?_⟩
    exact (mem_glue_lt (β := β) (q := q) a1 a2).1 ⟨hc, by simp only; omega⟩

/-- **Cutting.** A set of shape `β ++ l'`, where `β` ends and `l'` starts with a single bar, is
obtained by gluing sets of shapes `β` and `l'` that overlap. -/
theorem cut_shape {S : Finset Cell} (h : Shape S (β ++ l')) (hβ : β.getLast? = some 1)
    (hl : l'.head? = some 1) :
    ∃ σ S' q, Shape σ β ∧ Shape S' l' ∧ S = glue β.length q σ S' ∧
      lo (row σ ((β.length - 1 : ℕ) : ℤ)) - (row S' 0).card < q ∧
      q < lo (row σ ((β.length - 1 : ℕ) : ℤ)) + (row σ ((β.length - 1 : ℕ) : ℤ)).card := by
  have hβne : β ≠ [] := by rintro rfl; simp at hβ
  have hlne : l' ≠ [] := by rintro rfl; simp at hl
  have hR : 0 < β.length := List.length_pos_iff.2 hβne
  have hR' : 0 < l'.length := List.length_pos_iff.2 hlne
  have hlen : (β ++ l').length = β.length + l'.length := List.length_append
  -- the two rows at the cut
  have n1 : nb (row S ((β.length - 1 : ℕ) : ℤ)) = 1 := by
    rw [h.bars _ (by omega), List.getElem_append_left (by omega)]
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hβ
    exact Option.some.inj hβ
  have n2 : nb (row S (β.length : ℤ)) = 1 := by
    rw [h.bars _ (by omega), List.getElem_append_right (le_refl _)]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hR'] at hl
    simpa using Option.some.inj hl
  obtain ⟨p, p1, p2⟩ := eq_Ico_of_nb n1
  obtain ⟨q, q1, q2⟩ := eq_Ico_of_nb n2
  set n := (row S ((β.length - 1 : ℕ) : ℤ)).card
  set m := (row S (β.length : ℤ)).card
  let σ : Finset Cell := S.filter fun x : Cell => x.1 < (β.length : ℤ)
  let T : Finset Cell := S.filter fun x : Cell => ¬ x.1 < (β.length : ℤ)
  let S' := tr (-β.length) (-q) T
  have mσ : ∀ x, x ∈ σ ↔ x ∈ S ∧ x.1 < β.length := fun x => Finset.mem_filter
  have mT : ∀ x, x ∈ T ↔ x ∈ S ∧ ¬ x.1 < β.length := fun x => Finset.mem_filter
  have mS' : ∀ x : Cell, x ∈ S' ↔ (x.1 + β.length, x.2 + q) ∈ S ∧ 0 ≤ x.1 := by
    intro x
    rw [mem_tr, mT]; simp only [sub_neg_eq_add]
    exact and_congr_right fun _ => by omega
  have rσ : ∀ i : ℕ, i < β.length → row σ i = row S i := by
    intro i hi; ext c; rw [mem_row, mem_row, mσ]; simp [hi]
  have rS' : ∀ (i : ℕ) (c : ℤ), c ∈ row S' i ↔ c + q ∈ row S ((β.length + i : ℕ) : ℤ) := by
    intro i c; rw [mem_row, mem_row, mS']; push_cast
    rw [add_comm (β.length : ℤ)]; simp
  have hrow1 : ∀ c, ((((β.length - 1 : ℕ) : ℤ), c) ∈ S ↔ p ≤ c ∧ c < p + n) := fun c => by
    rw [← mem_row, p2, Finset.mem_Ico]
  have hrow2 : ∀ c, (((β.length : ℤ), c) ∈ S ↔ q ≤ c ∧ c < q + m) := fun c => by
    rw [← mem_row, q2, Finset.mem_Ico]
  have hσc : Connected Adj2 (σ : Set Cell) := by
    refine connected_part (G := {x : Cell | x ∈ σ ∧ x.1 = ((β.length - 1 : ℕ) : ℤ)}) h.conn
      (fun x hx => ((mσ x).1 hx).1) ?_ ?_
    · intro x hx y hy hyσ hadj
      refine ⟨hx, ?_⟩
      have h1 := ((mσ x).1 hx).2
      have h2 : ¬ y.1 < β.length := fun h' => hyσ ((mσ y).2 ⟨hy, h'⟩)
      unfold Adj2 at hadj; omega
    · rintro ⟨r, c⟩ ⟨hc, hr⟩ ⟨r', d⟩ ⟨hd, hr'⟩
      simp only at hr hr'; subst hr; subst hr'
      refine bar_conn (p := p) (n := n) (fun e h1 h2 => ?_) ((hrow1 c).1 ((mσ _).1 hc).1)
        ((hrow1 d).1 ((mσ _).1 hd).1)
      exact (mσ _).2 ⟨(hrow1 e).2 ⟨h1, h2⟩, by simp only; omega⟩
  have hTc : Connected Adj2 (T : Set Cell) := by
    refine connected_part (G := {x : Cell | x ∈ T ∧ x.1 = (β.length : ℤ)}) h.conn
      (fun x hx => ((mT x).1 hx).1) ?_ ?_
    · intro x hx y hy hyT hadj
      refine ⟨hx, ?_⟩
      have h1 := ((mT x).1 hx).2
      have h2 : y.1 < β.length := by
        by_contra h'; exact hyT ((mT y).2 ⟨hy, h'⟩)
      unfold Adj2 at hadj; omega
    · rintro ⟨r, c⟩ ⟨hc, hr⟩ ⟨r', d⟩ ⟨hd, hr'⟩
      simp only at hr hr'; subst hr; subst hr'
      refine bar_conn (p := q) (n := m) (fun e h1 h2 => ?_) ((hrow2 c).1 ((mT _).1 hc).1)
        ((hrow2 d).1 ((mT _).1 hd).1)
      exact (mT _).2 ⟨(hrow2 e).2 ⟨h1, h2⟩, by simp only; omega⟩
  have hσ : Shape σ β := by
    refine ⟨hβne, fun a ha => h.pos a (by simp [ha]), fun x hx => ?_, fun i hi => ?_, hσc, ?_, ?_⟩
    · have := (mσ x).1 hx; exact ⟨(h.rows x this.1).1, this.2⟩
    · rw [rσ i hi, h.bars i (by omega), List.getElem_append_left hi]
    · exact (mσ _).2 ⟨h.anch.1, by simp only; omega⟩
    · intro c hc; exact h.anch.2 c ((mσ _).1 hc).1
  have hS' : Shape S' l' := by
    refine ⟨hlne, fun a ha => h.pos a (by simp [ha]), fun x hx => ?_, fun i hi => ?_,
      connected_tr hTc, ?_, ?_⟩
    · have := (mS' x).1 hx
      have h3 := (h.rows _ this.1).2
      rw [hlen] at h3; push_cast at h3
      exact ⟨this.2, by omega⟩
    · rw [nb_congr q (rS' i), h.bars _ (by omega), List.getElem_append_right (by omega)]
      simp
    · refine (mS' _).2 ⟨?_, le_refl _⟩
      simpa using (hrow2 q).2 (by omega)
    · intro c hc
      have := ((mS' _).1 hc).1
      simp only [zero_add] at this
      have := (hrow2 _).1 this; omega
  refine ⟨σ, S', q, hσ, hS', ?_, ?_⟩
  · rw [glue]
    have : tr β.length q S' = T := by simp only [S', tr_tr, add_neg_cancel, tr_zero]
    rw [this, Finset.filter_union_filter_not_eq]
  · have e1 : row σ ((β.length - 1 : ℕ) : ℤ) = Finset.Ico p (p + n) := by
      rw [rσ _ (by omega), p2]
    have e2 : (row S' 0).card = m := by
      have := card_congr_shift q (rS' 0); simpa using this
    have e3 : (row σ ((β.length - 1 : ℕ) : ℤ)).card = n := by rw [rσ _ (by omega)]
    rw [e2, e3, e1, lo_Ico p1]
    -- some path crosses the cut
    have hx : (((0 : ℤ), (0 : ℤ)) : Cell) ∈ (S : Set Cell) := h.anch.1
    have hy : (((β.length : ℤ), q) : Cell) ∈ (S : Set Cell) := (hrow2 q).2 (by omega)
    obtain ⟨u, hu, hu1, v, hv, hv1, huv⟩ := exists_crossing (P := {x : Cell | x.1 < β.length})
      h.conn hx (by simp only [Set.mem_ofPred_eq]; omega) hy (by simp)
    simp only [Set.mem_ofPred_eq] at hu1 hv1
    have hur : u.1 = ((β.length - 1 : ℕ) : ℤ) ∧ v.1 = β.length ∧ u.2 = v.2 := by
      unfold Adj2 at huv; omega
    have h1 := (hrow1 u.2).1 (by rw [← hur.1]; exact hu)
    have h2 := (hrow2 v.2).1 (by rw [← hur.2.1]; exact hv)
    omega

/-- The pieces are determined by the glued set. -/
theorem glue_inj {σ₁ σ₂ S₁ S₂ : Finset Cell} {l₁ l₂ : List ℕ} {q₁ q₂ : ℤ}
    (h₁ : Shape σ₁ β) (h₂ : Shape σ₂ β) (k₁ : Shape S₁ l₁) (k₂ : Shape S₂ l₂)
    (h : glue β.length q₁ σ₁ S₁ = glue β.length q₂ σ₂ S₂) : σ₁ = σ₂ ∧ S₁ = S₂ ∧ q₁ = q₂ := by
  have a : ∀ {σ : Finset Cell}, Shape σ β → ∀ x ∈ σ, x.1 < β.length := fun h x hx => (h.rows x hx).2
  have b : ∀ {S : Finset Cell} {l}, Shape S l → ∀ x ∈ S, 0 ≤ x.1 := fun h x hx => (h.rows x hx).1
  have e1 : σ₁ = σ₂ := by
    ext x
    rw [← mem_glue_lt (q := q₁) (a h₁) (b k₁), h, mem_glue_lt (a h₂) (b k₂)]
  have e2 : tr β.length q₁ S₁ = tr β.length q₂ S₂ := by
    ext x
    rw [← mem_glue_ge (q := q₁) (a h₁) (b k₁), h, mem_glue_ge (a h₂) (b k₂)]
  have le : ∀ {S₁ S₂ : Finset Cell} {l₁ l₂ : List ℕ} {q₁ q₂ : ℤ}, Shape S₁ l₁ → Shape S₂ l₂ →
      tr β.length q₁ S₁ = tr β.length q₂ S₂ → q₂ ≤ q₁ := by
    intro S₁ S₂ l₁ l₂ q₁ q₂ k₁ k₂ e
    have h0 : ((β.length : ℤ), q₁) ∈ tr β.length q₁ S₁ := by simpa using k₁.anch.1
    rw [e, mem_tr] at h0
    have := k₂.anch.2 (q₁ - q₂) (by simpa using h0)
    omega
  have e3 : q₁ = q₂ := le_antisymm (le k₂ k₁ e2.symm) (le k₁ k₂ e2)
  subst e3
  refine ⟨e1, ?_, rfl⟩
  have := congrArg (tr (-β.length) (-q₁)) e2
  simpa only [tr_tr, neg_add_cancel, tr_zero] using this

end Glue
end Gaps
