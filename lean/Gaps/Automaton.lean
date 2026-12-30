import Mathlib

/-!
# Proposition A (i): the automaton accepts exactly the segments

Rows are `Fin R`. A segment is read column by column; a column is the set of filled rows.
`accepts_iff` says that a word of columns is accepted exactly when the cells it describes are
connected and row `r` has exactly `b r` bars. The word *is* the segment (translated so that it
starts in column `0`), and the automaton is deterministic, so each segment is counted once.
-/

namespace Gaps

/-! ### Connectedness -/

/-- `x` and `y` are joined by a path of `A`-adjacent points inside `S`. -/
def Conn {α : Type*} (A : α → α → Prop) (S : Set α) : α → α → Prop :=
  Relation.ReflTransGen fun x y => x ∈ S ∧ y ∈ S ∧ A x y

namespace Conn
variable {α : Type*} {A : α → α → Prop} {S T : Set α} {x y z : α}

theorem refl : Conn A S x x := Relation.ReflTransGen.refl
theorem trans (h : Conn A S x y) (h' : Conn A S y z) : Conn A S x z :=
  Relation.ReflTransGen.trans h h'
theorem single (hx : x ∈ S) (hy : y ∈ S) (h : A x y) : Conn A S x y :=
  Relation.ReflTransGen.single ⟨hx, hy, h⟩
theorem mono (hST : S ⊆ T) (h : Conn A S x y) : Conn A T x y :=
  by
  induction h with
  | refl => exact refl
  | tail _ h ih => exact ih.trans (single (hST h.1) (hST h.2.1) h.2.2)
theorem symm (hA : ∀ x y, A x y → A y x) (h : Conn A S x y) : Conn A S y x := by
  induction h with
  | refl => exact refl
  | tail _ h ih => exact (single h.2.1 h.1 (hA _ _ h.2.2)).trans ih
end Conn

/-- Every two points of `S` are joined inside `S`. -/
def Connected {α : Type*} (A : α → α → Prop) (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Conn A S x y

/-! ### Words of columns -/

variable {R : ℕ}

/-- Two cells `(row, column)` share an edge. -/
def Adj (x y : Fin R × ℕ) : Prop :=
  (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2)) ∨
  (x.2 = y.2 ∧ ((x.1 : ℕ) + 1 = y.1 ∨ (y.1 : ℕ) + 1 = x.1))

theorem Adj.symm (x y : Fin R × ℕ) (h : Adj x y) : Adj y x := by
  unfold Adj at *; rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨a.symm, b.symm⟩
  · exact Or.inr ⟨a.symm, b.symm⟩

/-- The cells described by a word of columns. -/
def cells (w : List (Finset (Fin R))) : Set (Fin R × ℕ) := {x | x.1 ∈ w.getD x.2 ∅}

theorem lt_of_mem_cells {w : List (Finset (Fin R))} {x : Fin R × ℕ} (h : x ∈ cells w) :
    x.2 < w.length := by
  by_contra hn
  have : w.getD x.2 ∅ = ∅ := List.getD_eq_default _ _ (by omega)
  simp only [cells, Set.mem_ofPred_eq, this] at h
  exact absurd h (Finset.notMem_empty _)

theorem mem_cells_append_left {u w : List (Finset (Fin R))} {x : Fin R × ℕ}
    (h : x.2 < u.length) : x ∈ cells (u ++ w) ↔ x ∈ cells u := by
  simp only [cells, Set.mem_ofPred_eq, List.getD_append _ _ _ _ h]

theorem mem_cells_mid {u w : List (Finset (Fin R))} {B : Finset (Fin R)} {r : Fin R} {n : ℕ}
    (h : n = u.length) : (r, n) ∈ cells (u ++ B :: w) ↔ r ∈ B := by
  subst h
  simp [cells]

theorem cells_subset_append (u w : List (Finset (Fin R))) : cells u ⊆ cells (u ++ w) :=
  fun _ hx => (mem_cells_append_left (lt_of_mem_cells hx)).2 hx

open Classical in
/-- The number of bars of row `r`: columns where `r` is filled and the previous column is not. -/
noncomputable def bars (w : List (Finset (Fin R))) (r : Fin R) : ℕ :=
  ((Finset.range w.length).filter
    fun j => (r, j) ∈ cells w ∧ ∀ i, i + 1 = j → (r, i) ∉ cells w).card

open Classical in
theorem bars_snoc (v : List (Finset (Fin R))) (L B : Finset (Fin R)) (r : Fin R) :
    bars (v ++ [L] ++ [B]) r = bars (v ++ [L]) r + if r ∈ B ∧ r ∉ L then 1 else 0 := by
  unfold bars
  have hlen : (v ++ [L] ++ [B]).length = (v ++ [L]).length + 1 := by simp
  rw [hlen, Finset.range_add_one, Finset.filter_insert]
  have hl : ((r, (v ++ [L]).length) ∈ cells (v ++ [L] ++ [B]) ∧
      ∀ i, i + 1 = (v ++ [L]).length → (r, i) ∉ cells (v ++ [L] ++ [B])) ↔ (r ∈ B ∧ r ∉ L) := by
    rw [mem_cells_mid rfl]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h i hi => ?_⟩
    · have := h v.length (by simp)
      rwa [mem_cells_append_left (by simp), mem_cells_mid rfl] at this
    · have : i = v.length := by simpa using hi
      subst this
      rwa [mem_cells_append_left (by simp), mem_cells_mid rfl]
  have hf : (Finset.range (v ++ [L]).length).filter
        (fun j => (r, j) ∈ cells (v ++ [L] ++ [B]) ∧
          ∀ i, i + 1 = j → (r, i) ∉ cells (v ++ [L] ++ [B]))
      = (Finset.range (v ++ [L]).length).filter
        (fun j => (r, j) ∈ cells (v ++ [L]) ∧ ∀ i, i + 1 = j → (r, i) ∉ cells (v ++ [L])) := by
    apply Finset.filter_congr
    intro j hj
    have hj := Finset.mem_range.1 hj
    rw [mem_cells_append_left hj]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    refine imp_congr_right fun hi => ?_
    rw [mem_cells_append_left (show i < _ by omega)]
  rw [hf]
  split_ifs with h1 h2 h2
  · rw [Finset.card_insert_of_notMem (by simp)]
  · exact absurd (hl.1 h1) h2
  · exact absurd (hl.2 h2) h1
  · rfl

open Classical in
theorem bars_le_append (u w : List (Finset (Fin R))) (r : Fin R) :
    bars u r ≤ bars (u ++ w) r := by
  unfold bars
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
  obtain ⟨hj, h1, h2⟩ := hj
  refine ⟨by rw [List.length_append]; omega, (mem_cells_append_left hj).2 h1, fun i hi => ?_⟩
  rw [mem_cells_append_left (show i < _ by omega)]
  exact h2 i hi

open Classical in
theorem bars_single (B : Finset (Fin R)) (r : Fin R) :
    bars [B] r = if r ∈ B then 1 else 0 := by
  unfold bars
  have h0 : (r, 0) ∈ cells [B] ↔ r ∈ B := by simp [cells]
  simp only [List.length_singleton, Finset.range_one, Finset.filter_singleton, h0]
  by_cases h : r ∈ B <;> simp [h]

/-- A word is a segment of shape `b`: no empty column, connected, `b r` bars in row `r`. -/
def IsSegment (b : Fin R → ℕ) (w : List (Finset (Fin R))) : Prop :=
  (∀ B ∈ w, B.Nonempty) ∧ Connected Adj (cells w) ∧ ∀ r, bars w r = b r

/-! ### The automaton -/

/-- A state: the phase of each row, and which open rows are in the same block. -/
structure St (R : ℕ) where
  p : Fin R → ℕ
  π : Fin R → Fin R → Prop

/-- One link of rule 3. -/
def Link (π : Fin R → Fin R → Prop) (B : Finset (Fin R)) (r s : Fin R) : Prop :=
  r ∈ B ∧ s ∈ B ∧ (π r s ∨ (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r)

open Classical in
/-- Rules 1 and 3. -/
noncomputable def St.next (q : St R) (B : Finset (Fin R)) : St R where
  p r := if (r ∈ B ↔ Odd (q.p r)) then q.p r else q.p r + 1
  π r s := r ∈ B ∧ s ∈ B ∧ Relation.ReflTransGen (Link q.π B) r s

/-- The column is nonempty, no row gets too many bars (rule 1), and no block is left behind
(rule 2). -/
def St.Allowed (b : Fin R → ℕ) (q : St R) (B : Finset (Fin R)) : Prop :=
  B.Nonempty ∧ (∀ r, (q.next B).p r ≤ 2 * b r) ∧ ∀ r, Odd (q.p r) → ∃ s ∈ B, q.π r s

/-- Every bar has begun and there is exactly one block. -/
def St.Accepting (b : Fin R → ℕ) (q : St R) : Prop :=
  (∀ r, 2 * b r ≤ q.p r + 1) ∧ (∃ r, Odd (q.p r)) ∧
    ∀ r s, Odd (q.p r) → Odd (q.p s) → q.π r s

/-- `q` accepts the word `w`. -/
def Accepts (b : Fin R → ℕ) : St R → List (Finset (Fin R)) → Prop
  | q, [] => q.Accepting b
  | q, B :: w => q.Allowed b B ∧ Accepts b (q.next B) w

/-- The start state. -/
def St.start : St R := ⟨fun _ => 0, fun _ _ => False⟩

/-! ### The invariant -/

open Classical in
/-- What the state knows after reading `v ++ [L]`. -/
structure Inv (b : Fin R → ℕ) (q : St R) (v : List (Finset (Fin R))) (L : Finset (Fin R)) :
    Prop where
  ne : ∀ B ∈ v ++ [L], B.Nonempty
  phase : ∀ r, q.p r + (if r ∈ L then 1 else 0) = 2 * bars (v ++ [L]) r
  le : ∀ r, q.p r ≤ 2 * b r
  reach : ∀ x ∈ cells (v ++ [L]), ∃ s ∈ L, Conn Adj (cells (v ++ [L])) x (s, v.length)
  block : ∀ r s, q.π r s ↔ r ∈ L ∧ s ∈ L ∧
    Conn Adj (cells (v ++ [L])) (r, v.length) (s, v.length)

variable {b : Fin R → ℕ} {q : St R} {v : List (Finset (Fin R))} {L B : Finset (Fin R)}

theorem Inv.odd (h : Inv b q v L) (r : Fin R) : Odd (q.p r) ↔ r ∈ L := by
  have := h.phase r
  by_cases hr : r ∈ L
  · simp only [hr, ite_true, iff_true] at this ⊢
    exact Nat.odd_iff.2 (by omega)
  · simp only [hr, ite_false, iff_false] at this ⊢
    rw [Nat.not_odd_iff]; omega

theorem Inv.next_phase (h : Inv b q v L) (r : Fin R) [Decidable (r ∈ B)] :
    (q.next B).p r + (if r ∈ B then 1 else 0) = 2 * bars (v ++ [L] ++ [B]) r := by
  classical
  have h1 := h.phase r
  have h2 := bars_snoc v L B r
  have h3 := h.odd r
  simp only [St.next, h3]
  by_cases hL : r ∈ L <;> by_cases hB : r ∈ B <;> simp [hL, hB] at h1 h2 ⊢ <;> omega

/-- Inside `S'`, a path from the new column either is in the new column, linked by rule 3, or
sits in the old part, attached to a row that is linked by rule 3. -/
theorem Inv.path (h : Inv b q v L) {r : Fin R} (hr : r ∈ B) {y : Fin R × ℕ}
    (hy : Conn Adj (cells (v ++ [L] ++ [B])) (r, v.length + 1) y) :
    (y.2 = v.length + 1 ∧ y.1 ∈ B ∧ Relation.ReflTransGen (Link q.π B) r y.1) ∨
    (y.2 ≤ v.length ∧ ∃ s ∈ B, s ∈ L ∧ Relation.ReflTransGen (Link q.π B) r s ∧
      Conn Adj (cells (v ++ [L])) (s, v.length) y) := by
  have hlen : (v ++ [L]).length = v.length + 1 := by simp
  induction hy with
  | refl => exact Or.inl ⟨rfl, hr, .refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨hyS, hzS, hadj⟩ := hyz
    have hz := lt_of_mem_cells hzS
    rw [List.length_append, hlen, List.length_singleton] at hz
    have old : ∀ x : Fin R × ℕ, x.2 ≤ v.length → x ∈ cells (v ++ [L] ++ [B]) →
        x ∈ cells (v ++ [L]) := fun x hx hm => (mem_cells_append_left (by omega)).1 hm
    have new : ∀ x : Fin R × ℕ, x.2 = v.length + 1 → x ∈ cells (v ++ [L] ++ [B]) → x.1 ∈ B := by
      rintro ⟨a, c⟩ hx hm
      exact (mem_cells_mid (by simpa [hlen] using hx)).1 hm
    have last : ∀ x : Fin R × ℕ, x.2 = v.length → x ∈ cells (v ++ [L]) → x.1 ∈ L := by
      rintro ⟨a, c⟩ hx hm
      exact (mem_cells_mid hx).1 hm
    rcases ih with ⟨hy2, hyB, hG⟩ | ⟨hy2, s, hsB, hsL, hG, hC⟩
    · rcases Nat.lt_or_ge v.length z.2 with hz2 | hz2
      · have hz2 : z.2 = v.length + 1 := by omega
        have hzB := new z hz2 hzS
        refine Or.inl ⟨hz2, hzB, hG.tail ⟨hyB, hzB, Or.inr ?_⟩⟩
        rcases hadj with ⟨_, h1⟩ | ⟨_, h1⟩
        · omega
        · exact h1
      · have hz' := old z hz2 hzS
        rcases hadj with ⟨h0, h1⟩ | ⟨h0, _⟩
        · have hzn : z.2 = v.length := by omega
          have hzL := last z hzn hz'
          refine Or.inr ⟨hz2, z.1, h0 ▸ hyB, hzL, h0 ▸ hG, ?_⟩
          have : ((z.1, v.length) : Fin R × ℕ) = z := by rw [← hzn]
          rw [this]; exact .refl
        · omega
    · have hy' := old y hy2 hyS
      rcases Nat.lt_or_ge v.length z.2 with hz2 | hz2
      · have hz2 : z.2 = v.length + 1 := by omega
        have hzB := new z hz2 hzS
        rcases hadj with ⟨h0, h1⟩ | ⟨h0, _⟩
        · have hyn : y.2 = v.length := by omega
          have hyL := last y hyn hy'
          have hy1 : y = (y.1, v.length) := by rw [← hyn]
          rw [hy1] at hC
          refine Or.inl ⟨hz2, hzB, ?_⟩
          rw [← h0]
          exact hG.tail ⟨hsB, h0 ▸ hzB, Or.inl ((h.block _ _).2 ⟨hsL, hyL, hC⟩)⟩
        · omega
      · exact Or.inr ⟨hz2, s, hsB, hsL, hG, hC.trans (.single hy' (old z hz2 hzS) hadj)⟩

/-- The invariant survives every allowed move. -/
theorem Inv.step (h : Inv b q v L) (ha : q.Allowed b B) : Inv b (q.next B) (v ++ [L]) B := by
  classical
  obtain ⟨hBne, hle, hblk⟩ := ha
  have hlen : (v ++ [L]).length = v.length + 1 := by simp
  have hsub := cells_subset_append (v ++ [L]) [B]
  have hBmem : ∀ r ∈ B, (r, v.length + 1) ∈ cells (v ++ [L] ++ [B]) :=
    fun r hr => (mem_cells_mid hlen.symm).2 hr
  have hLmem : ∀ r ∈ L, (r, v.length) ∈ cells (v ++ [L] ++ [B]) :=
    fun r hr => hsub ((mem_cells_mid rfl).2 hr)
  have right : ∀ r, r ∈ L → r ∈ B → Conn Adj (cells (v ++ [L] ++ [B]))
      (r, v.length) (r, v.length + 1) :=
    fun r h1 h2 => .single (hLmem r h1) (hBmem r h2) (Or.inl ⟨rfl, Or.inl rfl⟩)
  refine ⟨?_, fun r => ?_, hle, ?_, ?_⟩
  · intro C hC
    rcases List.mem_append.1 hC with hC | hC
    · exact h.ne C hC
    · rw [List.mem_singleton.1 hC]; exact hBne
  · convert h.next_phase (B := B) r
  · intro x hx
    rw [hlen]
    rcases Nat.lt_or_ge x.2 (v ++ [L]).length with hx2 | hx2
    · obtain ⟨s, hs, hc⟩ := h.reach x ((mem_cells_append_left hx2).1 hx)
      obtain ⟨t, htB, hst⟩ := hblk s ((h.odd s).2 hs)
      obtain ⟨_, htL, hc'⟩ := (h.block s t).1 hst
      exact ⟨t, htB, ((hc.trans hc').mono hsub).trans (right t htL htB)⟩
    · have := lt_of_mem_cells hx
      rw [List.length_append, hlen, List.length_singleton] at this
      have hx2 : x.2 = v.length + 1 := by omega
      have hx' : x = (x.1, v.length + 1) := by rw [← hx2]
      rw [hx'] at hx ⊢
      exact ⟨x.1, (mem_cells_mid hlen.symm).1 hx, .refl⟩
  · intro r s
    rw [hlen]
    constructor
    · rintro ⟨hr, hs, hG⟩
      refine ⟨hr, hs, ?_⟩
      clear hs
      induction hG with
      | refl => exact .refl
      | @tail t u _ htu ih =>
        obtain ⟨ht, hu, hl⟩ := htu
        refine ih.trans ?_
        rcases hl with hl | hl
        · obtain ⟨htL, huL, hc⟩ := (h.block t u).1 hl
          exact ((right t htL ht).symm Adj.symm).trans ((hc.mono hsub).trans (right u huL hu))
        · exact .single (hBmem t ht) (hBmem u hu) (Or.inr ⟨rfl, hl⟩)
    · rintro ⟨hr, hs, hc⟩
      rcases h.path hr hc with ⟨_, _, hG⟩ | ⟨h1, _⟩
      · exact ⟨hr, hs, hG⟩
      · simp at h1

/-- A forbidden move can never lead to a segment. -/
theorem Inv.stuck (h : Inv b q v L) (ha : ¬ q.Allowed b B) (w : List (Finset (Fin R))) :
    ¬ IsSegment b (v ++ [L] ++ B :: w) := by
  classical
  rintro ⟨hne, hconn, hbars⟩
  have hB : B.Nonempty := hne B (by simp)
  have hlen : (v ++ [L]).length = v.length + 1 := by simp
  apply ha
  refine ⟨hB, fun r => ?_, fun r hr => ?_⟩
  · have h1 := h.next_phase (B := B) r
    have h2 := bars_le_append (v ++ [L] ++ [B]) w r
    rw [List.append_assoc _ [B] w, List.singleton_append, hbars r] at h2
    split_ifs at h1 <;> omega
  · by_contra hno
    push Not at hno
    have hrL := (h.odd r).1 hr
    have key : ∀ y, Conn Adj (cells (v ++ [L] ++ B :: w)) (r, v.length) y →
        y.2 ≤ v.length ∧ Conn Adj (cells (v ++ [L])) (r, v.length) y := by
      intro y hy
      induction hy with
      | refl => exact ⟨le_refl _, .refl⟩
      | @tail y z _ hyz ih =>
        obtain ⟨hy2, hC⟩ := ih
        obtain ⟨hyS, hzS, hadj⟩ := hyz
        have hy' : y ∈ cells (v ++ [L]) := (mem_cells_append_left (by omega)).1 hyS
        rcases Nat.lt_or_ge v.length z.2 with hz2 | hz2
        · exfalso
          rcases hadj with ⟨h0, h1⟩ | ⟨h0, _⟩
          · have hyn : y.2 = v.length := by omega
            have hzn : z.2 = (v ++ [L]).length := by omega
            have hzB : z.1 ∈ B := (mem_cells_mid hzn).1 hzS
            have hy1 : y = (z.1, v.length) := Prod.ext h0 hyn
            rw [hy1] at hC hy'
            exact hno z.1 hzB ((h.block _ _).2 ⟨hrL, (mem_cells_mid rfl).1 hy', hC⟩)
          · omega
        · exact ⟨hz2, hC.trans (.single hy' ((mem_cells_append_left (by omega)).1 hzS) hadj)⟩
    obtain ⟨t, ht⟩ := hB
    have h1 : (r, v.length) ∈ cells (v ++ [L] ++ B :: w) :=
      cells_subset_append _ _ ((mem_cells_mid rfl).2 hrL)
    have h2 : (t, v.length + 1) ∈ cells (v ++ [L] ++ B :: w) := (mem_cells_mid hlen.symm).2 ht
    have := (key _ (hconn _ h1 _ h2)).1
    simp at this

theorem Inv.accepting_iff (h : Inv b q v L) :
    q.Accepting b ↔ IsSegment b (v ++ [L]) := by
  classical
  have hL : L.Nonempty := h.ne L (by simp)
  constructor
  · rintro ⟨h1, _, h3⟩
    refine ⟨h.ne, fun x hx y hy => ?_, fun r => ?_⟩
    · obtain ⟨s, hs, hxs⟩ := h.reach x hx
      obtain ⟨t, ht, hyt⟩ := h.reach y hy
      have := ((h.block s t).1 (h3 s t ((h.odd s).2 hs) ((h.odd t).2 ht))).2.2
      exact (hxs.trans this).trans (hyt.symm Adj.symm)
    · have a := h.phase r; have c := h.le r; have d := h1 r
      split_ifs at a <;> omega
  · rintro ⟨_, hc, hb⟩
    refine ⟨fun r => ?_, ?_, fun r s hr hs => ?_⟩
    · have a := h.phase r; rw [hb r] at a
      split_ifs at a <;> omega
    · obtain ⟨r, hr⟩ := hL; exact ⟨r, (h.odd r).2 hr⟩
    · have hr := (h.odd r).1 hr; have hs := (h.odd s).1 hs
      exact (h.block r s).2 ⟨hr, hs, hc _ ((mem_cells_mid rfl).2 hr) _ ((mem_cells_mid rfl).2 hs)⟩

theorem Inv.accepts_iff (w : List (Finset (Fin R))) :
    ∀ {q : St R} {v : List (Finset (Fin R))} {L : Finset (Fin R)}, Inv b q v L →
      (Accepts b q w ↔ IsSegment b (v ++ [L] ++ w)) := by
  induction w with
  | nil => intro q v L h; simpa [Accepts] using h.accepting_iff
  | cons B w ih =>
    intro q v L h
    by_cases ha : q.Allowed b B
    · have := ih (h.step ha)
      simp only [Accepts, ha, true_and, this]
      rw [List.append_assoc _ [B] w, List.singleton_append]
    · simp only [Accepts, ha, false_and, false_iff]
      exact h.stuck ha w

theorem Inv.start (hb : ∀ r, 1 ≤ b r) (hB : B.Nonempty) : Inv b (St.start.next B) [] B := by
  classical
  have hmem : ∀ x : Fin R × ℕ, x ∈ cells [B] ↔ x.2 = 0 ∧ x.1 ∈ B := by
    rintro ⟨r, j⟩
    constructor
    · intro h
      have := lt_of_mem_cells h
      have hj : j = 0 := by simpa using this
      subst hj; exact ⟨rfl, by simpa [cells] using h⟩
    · rintro ⟨h1, h2⟩; simp only at h1; subst h1; simpa [cells] using h2
  have hp : ∀ r, (St.start.next B : St R).p r = if r ∈ B then 1 else 0 := by
    intro r; by_cases h : r ∈ B <;> simp [St.next, St.start, h]
  refine ⟨by simpa using hB, fun r => ?_, fun r => ?_, ?_, fun r s => ?_⟩
  · rw [hp, List.nil_append, bars_single]; split_ifs <;> rfl
  · rw [hp]; have := hb r; split_ifs <;> omega
  · intro x hx
    have hx' := (hmem x).1 hx
    exact ⟨x.1, hx'.2, by rw [show x = (x.1, 0) from Prod.ext rfl hx'.1]; exact .refl⟩
  · constructor
    · rintro ⟨hr, hs, hG⟩
      refine ⟨hr, hs, ?_⟩
      clear hs
      induction hG with
      | refl => exact .refl
      | @tail t u _ htu ih =>
        obtain ⟨ht, hu, hl⟩ := htu
        rcases hl with hl | hl
        · exact hl.elim
        · exact ih.trans (.single ((hmem _).2 ⟨rfl, ht⟩) ((hmem _).2 ⟨rfl, hu⟩) (Or.inr ⟨rfl, hl⟩))
    · rintro ⟨hr, hs, hc⟩
      refine ⟨hr, hs, ?_⟩
      have key : ∀ y, Conn Adj (cells [B]) (r, 0) y →
          Relation.ReflTransGen (Link (St.start (R := R)).π B) r y.1 := by
        intro y hy
        induction hy with
        | refl => exact .refl
        | @tail y z _ hyz ih =>
          obtain ⟨h1, h2, h3⟩ := hyz
          have h1 := (hmem _).1 h1; have h2 := (hmem _).1 h2
          rcases h3 with ⟨_, h3⟩ | ⟨_, h3⟩
          · omega
          · exact ih.tail ⟨h1.2, h2.2, Or.inr h3⟩
      exact key _ hc

/-- **Proposition A (i).** The automaton accepts exactly the segments of shape `b`. -/
theorem accepts_iff (hb : ∀ r, 1 ≤ b r) (w : List (Finset (Fin R))) :
    Accepts b St.start w ↔ w ≠ [] ∧ IsSegment b w := by
  cases w with
  | nil =>
    simp only [Accepts, ne_eq, not_true_eq_false, false_and, iff_false]
    rintro ⟨_, ⟨r, hr⟩, _⟩
    simp [St.start] at hr
  | cons B w =>
    by_cases hB : B.Nonempty
    · have ha : (St.start : St R).Allowed b B := by
        refine ⟨hB, (Inv.start hb hB).le, fun r hr => ?_⟩
        simp [St.start] at hr
      have := (Inv.start hb hB).accepts_iff w
      simp only [Accepts, ha, true_and, this]
      simp
    · constructor
      · rintro ⟨h, _⟩; exact absurd h.1 hB
      · rintro ⟨_, h, _⟩; exact absurd (h B (by simp)) hB

end Gaps
