import Gaps.Polyomino

/-!
# Brute force inside Lean

`Ps n` lists all polyominoes with `n + 1` cells, one for each translation class, by adding one cell at
a time to a single cell. `count_eq_list` proves that the list is complete and has no repetitions, so the
numbers `count k n` for small `n` can be computed from the definitions alone. Nothing about generating
functions is used here.
-/

namespace Gaps

/-- The cells of an `n × n` square, in a fixed order. -/
def grid (n : ℕ) : List Cell :=
  (List.range n).flatMap fun i : ℕ => (List.range n).map fun j : ℕ => ((i : ℤ), (j : ℤ))
def nbrs (x : Cell) : List Cell := [(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)]
/-- Add the cell `y`, and move the result back into the corner. -/
def addCell (n : ℕ) (l : List Cell) (y : Cell) : List Cell :=
  (grid n).filter fun x => (x.1 + min y.1 0, x.2 + min y.2 0) ∈ y :: l
def Ps : ℕ → List (List Cell)
  | 0 => [[(0, 0)]]
  | n + 1 => ((Ps n).flatMap fun l =>
      ((l.flatMap nbrs).filter (· ∉ l)).dedup.map (addCell (n + 2) l)).dedup

theorem mem_grid {n : ℕ} {x : Cell} : x ∈ grid n ↔ (0 ≤ x.1 ∧ x.1 < n) ∧ 0 ≤ x.2 ∧ x.2 < n := by
  simp only [grid, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; simp only; omega
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨x.1.toNat, by omega, x.2.toNat, by omega, Prod.ext (by simp only; omega) (by simp only; omega)⟩

theorem mem_nbrs {x y : Cell} : y ∈ nbrs x ↔ Adj2 x y := by
  obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y
  simp only [nbrs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Adj2]
  omega

/-- What holds for every list in `Ps n`. -/
structure Nice (n : ℕ) (l : List Cell) : Prop where
  canon : l = (grid n).filter (· ∈ l)
  box : ∀ x ∈ l, (0 ≤ x.1 ∧ x.1 < n) ∧ 0 ≤ x.2 ∧ x.2 < n
  top : ∃ x ∈ l, x.1 = 0
  left : ∃ x ∈ l, x.2 = 0
  conn : Connected Adj2 (l.toFinset : Set Cell)
  card : l.toFinset.card = n

theorem conn_insert {S : Finset Cell} {x y : Cell} (h : Connected Adj2 (S : Set Cell)) (hx : x ∈ S)
    (ha : Adj2 x y) : Connected Adj2 ((insert y S : Finset Cell) : Set Cell) := by
  have hs : (S : Set Cell) ⊆ ((insert y S : Finset Cell) : Set Cell) := by
    intro z hz; simp only [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hz
  have hy : y ∈ ((insert y S : Finset Cell) : Set Cell) := by simp
  have two : ∀ z ∈ ((insert y S : Finset Cell) : Set Cell),
      Conn Adj2 ((insert y S : Finset Cell) : Set Cell) z x ∧
      Conn Adj2 ((insert y S : Finset Cell) : Set Cell) x z := by
    intro z hz
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hz) with rfl | hz
    · exact ⟨Conn.single hy (hs hx) (Adj2.symm _ _ ha), Conn.single (hs hx) hy ha⟩
    · exact ⟨(h z hz x hx).mono hs, (h x hx z hz).mono hs⟩
  exact fun u hu v hv => (two u hu).1.trans (two v hv).2

theorem addCell_set {n : ℕ} {l : List Cell} (h : Nice n l) {x y : Cell} (hx : x ∈ l) (ha : Adj2 x y) :
    (addCell (n + 1) l y).toFinset = tr (-min y.1 0) (-min y.2 0) (insert y l.toFinset) := by
  ext z
  have e : (z.1 - -min y.1 0, z.2 - -min y.2 0) = (z.1 + min y.1 0, z.2 + min y.2 0) := by
    simp only [sub_neg_eq_add]
  rw [mem_tr, e, List.mem_toFinset, addCell, List.mem_filter, decide_eq_true_eq, mem_grid,
    Finset.mem_insert, List.mem_toFinset, List.mem_cons]
  refine ⟨fun h => h.2, fun hz => ⟨?_, hz⟩⟩
  have hb := h.box x hx
  have hy : (-1 ≤ y.1 ∧ y.1 ≤ n) ∧ -1 ≤ y.2 ∧ y.2 ≤ n := by unfold Adj2 at ha; omega
  rcases hz with hz | hz
  · have h1 := congrArg Prod.fst hz; have h2 := congrArg Prod.snd hz
    simp only at h1 h2; push_cast; omega
  · have := h.box _ hz
    simp only at this; push_cast; omega

theorem nice_add {n : ℕ} {l : List Cell} (h : Nice n l) {x y : Cell} (hx : x ∈ l) (ha : Adj2 x y)
    (hy : y ∉ l) : Nice (n + 1) (addCell (n + 1) l y) := by
  have hs := addCell_set h hx ha
  have hm : ∀ z, z ∈ addCell (n + 1) l y ↔ (z.1 + min y.1 0, z.2 + min y.2 0) ∈ insert y l.toFinset := by
    intro z
    rw [← List.mem_toFinset, hs, mem_tr]; simp only [sub_neg_eq_add]
  refine ⟨?_, fun z hz => ?_, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [addCell]
    refine List.filter_congr fun z hz => ?_
    rw [decide_eq_decide, addCell, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
  · exact mem_grid.1 (List.mem_filter.1 hz).1
  · by_cases h0 : y.1 < 0
    · refine ⟨(y.1 - min y.1 0, y.2 - min y.2 0), (hm _).2 (by simp), by simp only; omega⟩
    · obtain ⟨t, ht, h1⟩ := h.top
      refine ⟨(t.1 - min y.1 0, t.2 - min y.2 0), (hm _).2 (by simp [ht]), by simp only; omega⟩
  · by_cases h0 : y.2 < 0
    · refine ⟨(y.1 - min y.1 0, y.2 - min y.2 0), (hm _).2 (by simp), by simp only; omega⟩
    · obtain ⟨t, ht, h1⟩ := h.left
      refine ⟨(t.1 - min y.1 0, t.2 - min y.2 0), (hm _).2 (by simp [ht]), by simp only; omega⟩
  · rw [hs]; exact connected_tr (conn_insert h.conn (List.mem_toFinset.2 hx) ha)
  · rw [hs, card_tr, Finset.card_insert_of_notMem (by simpa using hy), h.card]

theorem nice_Ps (n : ℕ) : ∀ l ∈ Ps n, Nice (n + 1) l := by
  induction n with
  | zero =>
    intro l hl
    obtain rfl : l = [(0, 0)] := by simpa [Ps] using hl
    refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
    intro x hx y hy
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.coe_singleton,
      Set.mem_singleton_iff] at hx hy
    rw [hx, hy]; exact Conn.refl
  | succ n ih =>
    intro l hl
    simp only [Ps, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq] at hl
    obtain ⟨l', hl', y, ⟨⟨x, hx, hxy⟩, hy⟩, rfl⟩ := hl
    exact nice_add (ih l' hl') hx (mem_nbrs.1 hxy) hy

/-- A connected set that is not used up has a cell next to the used part. -/
theorem exists_next {S T : Finset Cell} (h : Connected Adj2 (S : Set Cell)) (hT : T ⊆ S)
    (hne : T.Nonempty) (hST : T ≠ S) : ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ Adj2 x y := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb, hb'⟩ : ∃ b ∈ S, b ∉ T := by
    by_contra hc; push Not at hc; exact hST (Finset.Subset.antisymm hT hc)
  by_contra hc
  push Not at hc
  have key : ∀ c, Conn Adj2 (S : Set Cell) a c → c ∈ T := by
    intro c hc'
    induction hc' with
    | refl => exact ha
    | tail _ h2 ih =>
      by_contra hn
      exact hc _ ih _ h2.2.1 hn h2.2.2
  exact hb' (key b (h a (hT ha) b hb))

/-- `Ps` is complete: each polyomino contains, for each smaller size, a translate from the list. -/
theorem complete {S : Finset Cell} (h : IsPolyomino S) (n : ℕ) (hn : n + 1 ≤ S.card) :
    ∃ l ∈ Ps n, ∃ a b, tr a b l.toFinset ⊆ S := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := h.1
    refine ⟨[(0, 0)], by simp [Ps], x.1, x.2, fun z hz => ?_⟩
    rw [mem_tr] at hz
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton,
      Prod.mk.injEq] at hz
    rwa [show z = x from Prod.ext (by omega) (by omega)]
  | succ n ih =>
    obtain ⟨l, hl, a, b, hs⟩ := ih (by omega)
    have hN := nice_Ps n l hl
    obtain ⟨x, hx, y, hy, hyT, hxy⟩ := exists_next h.2 hs
      (Finset.card_pos.1 (by rw [card_tr, hN.card]; omega))
      (fun e => by have := congrArg Finset.card e; rw [card_tr, hN.card] at this; omega)
    rw [mem_tr] at hx hyT
    have hx : (x.1 - a, x.2 - b) ∈ l := List.mem_toFinset.1 hx
    have hyl : (y.1 - a, y.2 - b) ∉ l := fun h => hyT (List.mem_toFinset.2 h)
    have ha : Adj2 (x.1 - a, x.2 - b) (y.1 - a, y.2 - b) := by
      unfold Adj2 at hxy ⊢; simp only; omega
    refine ⟨addCell (n + 2) l (y.1 - a, y.2 - b), ?_, a + min (y.1 - a) 0, b + min (y.2 - b) 0, ?_⟩
    · simp only [Ps, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨l, hl, _, ⟨⟨_, hx, mem_nbrs.2 ha⟩, hyl⟩, rfl⟩
    · rw [addCell_set hN hx ha, tr_tr]
      intro z hz
      rw [mem_tr, Finset.mem_insert] at hz
      rcases hz with hz | hz
      · simp only [Prod.mk.injEq] at hz
        rwa [show z = y from Prod.ext (by omega) (by omega)]
      · apply hs; rw [mem_tr]
        convert hz using 2 <;> ring

theorem nice_unique {n : ℕ} {l l' : List Cell} (h : Nice n l) (h' : Nice n l') {a b : ℤ}
    (e : l'.toFinset = tr a b l.toFinset) : l = l' := by
  have m : ∀ z, z ∈ l' ↔ (z.1 - a, z.2 - b) ∈ l := fun z => by
    rw [← List.mem_toFinset, e, mem_tr, List.mem_toFinset]
  have m' : ∀ z ∈ l, (z.1 + a, z.2 + b) ∈ l' := fun z hz => (m _).2 (by simpa using hz)
  have ha : a = 0 := by
    obtain ⟨t, ht, h0⟩ := h.top; obtain ⟨t', ht', h0'⟩ := h'.top
    have h1 := h'.box _ (m' t ht); have h2 := h.box _ ((m t').1 ht')
    simp only at h1 h2; omega
  have hb : b = 0 := by
    obtain ⟨t, ht, h0⟩ := h.left; obtain ⟨t', ht', h0'⟩ := h'.left
    have h1 := h'.box _ (m' t ht); have h2 := h.box _ ((m t').1 ht')
    simp only at h1 h2; omega
  subst ha hb
  rw [h.canon, h'.canon]
  refine List.filter_congr fun z _ => ?_
  rw [decide_eq_decide, m]; simp

theorem nodup_Ps (n : ℕ) : (Ps n).Nodup := by
  cases n with
  | zero => simp [Ps]
  | succ n => exact List.nodup_dedup _

/-- **The brute-force count is the number of polyominoes.** -/
theorem count_eq_list (k n : ℕ) :
    count k (n + 1) = ((Ps n).filter fun l => gaps l.toFinset = k).length := by
  classical
  set F := (Ps n).filter fun l => gaps l.toFinset = k with hF
  have hN : ∀ l ∈ F, Nice (n + 1) l := fun l hl => nice_Ps n l (List.mem_filter.1 hl).1
  have hp : ∀ l ∈ F, IsPolyomino l.toFinset := fun l hl =>
    ⟨by obtain ⟨x, hx, _⟩ := (hN l hl).top; exact ⟨x, List.mem_toFinset.2 hx⟩, (hN l hl).conn⟩
  have hc : F.length = Nat.card {l // l ∈ F.toFinset} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe,
      List.toFinset_card_of_nodup ((nodup_Ps n).filter _)]
  rw [hc, count]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun l : {l // l ∈ F.toFinset} =>
    (⟨Quotient.mk translation ⟨l.1.toFinset, hp _ (List.mem_toFinset.1 l.2)⟩, _, rfl,
      (hN _ (List.mem_toFinset.1 l.2)).card, by
        have := (List.mem_filter.1 (List.mem_toFinset.1 l.2)).2; simpa using this⟩ :
      {c : Quotient translation // ∃ S, Quotient.mk translation S = c ∧ S.1.card = n + 1 ∧
        gaps S.1 = k})) ⟨fun l l' h => ?_, ?_⟩)
  · obtain ⟨a, b, e⟩ := Quotient.exact (congrArg Subtype.val h)
    exact Subtype.ext (nice_unique (hN _ (List.mem_toFinset.1 l.2)) (hN _ (List.mem_toFinset.1 l'.2)) e)
  · rintro ⟨c, S, rfl, h1, h2⟩
    obtain ⟨l, hl, a, b, hs⟩ := complete S.2 n (by omega)
    have e : tr a b l.toFinset = S.1 :=
      Finset.eq_of_subset_of_card_le hs (by rw [card_tr, (nice_Ps n l hl).card, h1])
    have hlF : l ∈ F := List.mem_filter.2 ⟨hl, by
      rw [decide_eq_true_eq, ← h2, ← e, gaps_tr]⟩
    exact ⟨⟨l, List.mem_toFinset.2 hlF⟩, Subtype.ext (Quotient.sound ⟨a, b, e.symm⟩)⟩

/-- Rows: number of cells `n = 1, …, 5`; columns: 0 and 1 gaps. The last number is the total. -/
theorem brute_force_5 : (List.range 5).map (fun n => (count 0 (n + 1), count 1 (n + 1), (Ps n).length)) =
    [(1, 0, 1), (2, 0, 2), (6, 0, 6), (19, 0, 19), (61, 2, 63)] := by
  simp only [count_eq_list]
  decide +kernel

end Gaps
