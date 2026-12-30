import Gaps.Bars
import Gaps.Cuts

/-!
# Shapes as bar endpoints

A set of cells of shape `l` is the same as a choice of first and last column for every bar, subject
to the constraints `base l`, such that the graph of touching bars is connected.
-/

namespace Gaps

/-- The bars of the shape `l`: a row, and a position in this row. -/
abbrev Bar (l : List ℕ) := Σ i : Fin l.length, Fin (l[i.1]'i.2)
/-- The coordinates: `(B, false)` is the first column of the bar `B`, `(B, true)` the last. -/
abbrev Co (l : List ℕ) := Bar l × Bool

variable {l : List ℕ}

/-- Every bar is nonempty, and consecutive bars of a row are separated. -/
def base (l : List ℕ) : Finset (Co l × Co l × ℤ) :=
  (Finset.univ.image fun B : Bar l => ((B, false), (B, true), (0 : ℤ))) ∪
  ((Finset.univ.filter fun p : Bar l × Bar l => p.1.1 = p.2.1 ∧ p.1.2.1 + 1 = p.2.2.1).image
    fun p => ((p.1, true), (p.2, false), (2 : ℤ)))

/-- The two constraints that say that two bars in neighbouring rows touch. -/
def tcons (e : Bar l × Bar l) : Finset (Co l × Co l × ℤ) :=
  {((e.1, false), (e.2, true), 0), ((e.2, false), (e.1, true), 0)}

/-- The constraints for shapes in which all pairs of `E` touch. -/
def Cs (l : List ℕ) (E : Finset (Bar l × Bar l)) : Finset (Co l × Co l × ℤ) :=
  base l ∪ E.biUnion tcons

/-- Pairs of bars in consecutive rows. -/
def pairs (l : List ℕ) : Finset (Bar l × Bar l) :=
  Finset.univ.filter fun p => p.1.1.1 + 1 = p.2.1.1

/-- The pairs of bars that touch. -/
def Tv (v : Co l → ℤ) : Finset (Bar l × Bar l) :=
  (pairs l).filter fun p => v (p.1, false) ≤ v (p.2, true) ∧ v (p.2, false) ≤ v (p.1, true)

/-- The graph of a set of pairs of bars. -/
def bg (E : Finset (Bar l × Bar l)) (B B' : Bar l) : Prop := (B, B') ∈ E ∨ (B', B) ∈ E
theorem bg_symm {E : Finset (Bar l × Bar l)} (B B' : Bar l) (h : bg E B B') : bg E B' B := h.symm

/-- The pairs `E` join all bars. -/
def ConnB (E : Finset (Bar l × Bar l)) : Prop := Connected (bg E) Set.univ

/-- The cells of a choice of endpoints. -/
def toS (v : Co l → ℤ) : Finset Cell :=
  Finset.univ.biUnion fun B : Bar l =>
    (Finset.Icc (v (B, false)) (v (B, true))).image fun c => ((B.1.1 : ℤ), c)

theorem mem_toS {v : Co l → ℤ} {r c : ℤ} :
    (r, c) ∈ toS v ↔ ∃ B : Bar l, (B.1.1 : ℤ) = r ∧ v (B, false) ≤ c ∧ c ≤ v (B, true) := by
  simp only [toS, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro ⟨B, d, h, h1, rfl⟩; exact ⟨B, h1, h⟩
  · rintro ⟨B, h1, h⟩; exact ⟨B, c, h, h1, rfl⟩

/-- The number of cells of row `i`. -/
def rowLen' (i : Fin l.length) (v : Co l → ℤ) : ℤ :=
  ∑ j : Fin (l[i.1]'i.2), (v (⟨i, j⟩, true) - v (⟨i, j⟩, false) + 1)
/-- The number of cells. -/
def sizeC (v : Co l → ℤ) : ℤ := ∑ B : Bar l, (v (B, true) - v (B, false) + 1)

/-- The endpoints satisfy the constraints of `base l`. -/
def Valid (v : Co l → ℤ) : Prop := ∀ c ∈ base l, v c.1 + c.2.2 ≤ v c.2.1

theorem valid_iff {v : Co l → ℤ} : Valid v ↔
    ∀ i : Fin l.length, Chain (fun j => v (⟨i, j⟩, false)) (fun j => v (⟨i, j⟩, true)) := by
  constructor
  · intro h i
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · have := h ((⟨i, j⟩, false), (⟨i, j⟩, true), 0)
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨⟨i, j⟩, Finset.mem_univ _, rfl⟩))
      simpa using this
    · exact h ((⟨i, j⟩, true), (⟨i, ⟨j.1 + 1, hj⟩⟩, false), 2)
        (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(⟨i, j⟩, ⟨i, ⟨j.1 + 1, hj⟩⟩),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩))
  · intro h c hc
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.1 hc
      simpa using (h i).le j
    · obtain ⟨⟨⟨i, j⟩, ⟨i', k⟩⟩, hp, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hp
      simp only at h1 h2; subst h1
      have := (h i).sep j (by rw [h2]; exact k.2)
      have e : (⟨j.1 + 1, by rw [h2]; exact k.2⟩ : Fin (l[i.1]'i.2)) = k := Fin.ext h2
      rwa [e] at this

/-- A cell lies in only one bar, and horizontal neighbours lie in the same bar. -/
theorem Valid.eq_bar {v : Co l → ℤ} (h : Valid v) {B B' : Bar l} {c d : ℤ} (hr : B.1.1 = B'.1.1)
    (hB : v (B, false) ≤ c ∧ c ≤ v (B, true)) (hB' : v (B', false) ≤ d ∧ d ≤ v (B', true))
    (h1 : d - c ≤ 1) (h2 : c - d ≤ 1) : B = B' := by
  obtain ⟨i, j⟩ := B; obtain ⟨i', k⟩ := B'
  obtain rfl : i = i' := Fin.ext hr
  rw [((valid_iff.1 h) i).eq_of_near hB hB' h1 h2]

theorem card_toS {v : Co l → ℤ} (h : Valid v) : ((toS v).card : ℤ) = sizeC v := by
  rw [toS, Finset.card_biUnion]
  · rw [sizeC]; push_cast
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.card_image_of_injective _ fun a b h => (Prod.mk.inj h).2, Int.card_Icc]
    have := ((valid_iff.1 h) B.1).le B.2
    simp only [Sigma.eta] at this; omega
  · intro B _ B' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_image, Finset.mem_Icc] at hx hx'
    obtain ⟨c, hc, rfl⟩ := hx; obtain ⟨d, hd, e⟩ := hx'
    simp only [Prod.mk.injEq] at e
    exact hne (h.eq_bar (by omega) hc hd (by omega) (by omega))

theorem mem_row_toS {v : Co l → ℤ} {i : Fin l.length} {c : ℤ} : c ∈ row (toS v) (i.1 : ℤ) ↔
    ∃ j, v (⟨i, j⟩, false) ≤ c ∧ c ≤ v (⟨i, j⟩, true) := by
  rw [mem_row, mem_toS]
  constructor
  · rintro ⟨⟨i', j⟩, h, h'⟩
    obtain rfl : i' = i := Fin.ext (by exact_mod_cast h)
    exact ⟨j, h'⟩
  · rintro ⟨j, h⟩; exact ⟨⟨i, j⟩, rfl, h⟩

theorem card_row_toS {v : Co l → ℤ} (h : Valid v) (i : Fin l.length) :
    ((row (toS v) (i.1 : ℤ)).card : ℤ) = rowLen' i v := by
  classical
  have e : row (toS v) (i.1 : ℤ) = Finset.univ.biUnion fun j : Fin (l[i.1]'i.2) =>
      Finset.Icc (v (⟨i, j⟩, false)) (v (⟨i, j⟩, true)) := by
    ext c; rw [mem_row_toS]; simp
  rw [e, Finset.card_biUnion]
  · rw [rowLen']; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have := ((valid_iff.1 h) i).le j
    rw [Int.card_Icc]; omega
  · intro j _ k _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro c hc hc'
    rw [Finset.mem_Icc] at hc hc'
    exact hne (((valid_iff.1 h) i).eq_of_near hc hc' (by omega) (by omega))

theorem mem_Tv {v : Co l → ℤ} {B B' : Bar l} : (B, B') ∈ Tv v ↔ B.1.1 + 1 = B'.1.1 ∧
    v (B, false) ≤ v (B', true) ∧ v (B', false) ≤ v (B, true) := by simp [Tv, pairs]

/-- The cells are connected if and only if the graph of touching bars is. -/
theorem conn_iff {v : Co l → ℤ} (h : Valid v) :
    Connected Adj2 (toS v : Set Cell) ↔ ConnB (Tv v) := by
  have hle : ∀ B : Bar l, v (B, false) ≤ v (B, true) := fun B => ((valid_iff.1 h) B.1).le B.2
  constructor
  · intro hc B _ B' _
    have hB : (((B.1.1 : ℤ), v (B, false)) : Cell) ∈ (toS v : Set Cell) :=
      Finset.mem_coe.2 (mem_toS.2 ⟨B, rfl, le_rfl, hle B⟩)
    have hB' : (((B'.1.1 : ℤ), v (B', false)) : Cell) ∈ (toS v : Set Cell) :=
      Finset.mem_coe.2 (mem_toS.2 ⟨B', rfl, le_rfl, hle B'⟩)
    have key : ∀ y, Conn Adj2 (toS v : Set Cell) ((B.1.1 : ℤ), v (B, false)) y →
        ∀ D : Bar l, (D.1.1 : ℤ) = y.1 → v (D, false) ≤ y.2 ∧ y.2 ≤ v (D, true) →
        Conn (bg (Tv v)) Set.univ B D := by
      intro y hy
      induction hy with
      | refl =>
        intro D h1 h2
        rw [h.eq_bar (B := B) (B' := D) (by simp only at h1; omega) ⟨le_rfl, hle B⟩ h2
          (by simp) (by simp)]
        exact Conn.refl
      | @tail y z _ hyz ih =>
        intro D h1 h2
        obtain ⟨D', h3, h4⟩ := mem_toS.1 (Finset.mem_coe.1 hyz.1)
        have ih := ih D' h3 h4
        rcases hyz.2.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rwa [h.eq_bar (B := D') (B' := D) (by omega) h4 h2 (by omega) (by omega)] at ih
        · refine ih.trans (Conn.single trivial trivial ?_)
          rcases e2 with e2 | e2
          · exact Or.inl (mem_Tv.2 ⟨by omega, by omega, by omega⟩)
          · exact Or.inr (mem_Tv.2 ⟨by omega, by omega, by omega⟩)
    exact key _ (hc _ hB _ hB') B' rfl ⟨le_rfl, hle B'⟩
  · intro hc x hx y hy
    obtain ⟨B, h1, h2⟩ := mem_toS.1 (Finset.mem_coe.1 hx)
    obtain ⟨B', h1', h2'⟩ := mem_toS.1 (Finset.mem_coe.1 hy)
    have bar : ∀ (D : Bar l) (c d : ℤ), v (D, false) ≤ c ∧ c ≤ v (D, true) →
        v (D, false) ≤ d ∧ d ≤ v (D, true) →
        Conn Adj2 (toS v : Set Cell) ((D.1.1 : ℤ), c) ((D.1.1 : ℤ), d) := by
      intro D c d h1 h2
      refine bar_conn (p := v (D, false)) (n := (v (D, true) - v (D, false) + 1).toNat)
        (fun e h3 h4 => Finset.mem_coe.2 (mem_toS.2 ⟨D, rfl, h3, by omega⟩)) (by omega) (by omega)
    have key : ∀ D, Conn (bg (Tv v)) Set.univ B D → ∀ d, v (D, false) ≤ d ∧ d ≤ v (D, true) →
        Conn Adj2 (toS v : Set Cell) x ((D.1.1 : ℤ), d) := by
      intro D hD
      induction hD with
      | refl =>
        intro d hd
        have := bar B x.2 d h2 hd
        rw [h1] at this ⊢; exact this
      | @tail D D' _ hDD ih =>
        intro d hd
        have hl := hle D; have hl' := hle D'
        rcases hDD.2.2 with ht | ht
        all_goals
          obtain ⟨e1, e2, e3⟩ := mem_Tv.1 ht
          have hc1 : v (D, false) ≤ max (v (D, false)) (v (D', false)) ∧
            max (v (D, false)) (v (D', false)) ≤ v (D, true) := by omega
          have hc2 : v (D', false) ≤ max (v (D, false)) (v (D', false)) ∧
            max (v (D, false)) (v (D', false)) ≤ v (D', true) := by omega
          refine ((ih _ hc1).trans (Conn.single ?_ ?_ ?_)).trans (bar D' _ d hc2 hd)
          · exact Finset.mem_coe.2 (mem_toS.2 ⟨D, rfl, hc1⟩)
          · exact Finset.mem_coe.2 (mem_toS.2 ⟨D', rfl, hc2⟩)
          · refine Or.inr ⟨rfl, ?_⟩
            simp only; omega
    have := key B' (hc B trivial B' trivial) y.2 h2'
    rwa [h1'] at this

/-- The origin: the first column of the first bar of the first row. -/
def IsO (o : Bar l) : Prop := o.1.1 = 0 ∧ o.2.1 = 0

theorem Valid.o_le {v : Co l → ℤ} (h : Valid v) {o : Bar l} (ho : IsO o) {B : Bar l}
    (hB : B.1.1 = 0) : v (o, false) ≤ v (B, false) := by
  obtain ⟨i, j⟩ := o; obtain ⟨i', k⟩ := B
  obtain rfl : i = i' := Fin.ext (ho.1.trans (Eq.symm hB))
  rcases eq_or_lt_of_le (show j ≤ k from by rw [Fin.le_def, ho.2]; exact Nat.zero_le _) with e | e
  · rw [e]
  · have := ((valid_iff.1 h) i).lt e; have := ((valid_iff.1 h) i).le j
    simp only at *; omega

theorem toS_shape {v : Co l → ℤ} (h : Valid v) (hne : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) {o : Bar l}
    (ho : IsO o) (h0 : v (o, false) = 0) (hc : ConnB (Tv v)) : Shape (toS v) l := by
  refine ⟨hne, hpos, ?_, ?_, (conn_iff h).2 hc, ?_, ?_⟩
  · rintro ⟨r, c⟩ hx
    obtain ⟨B, h1, _⟩ := mem_toS.1 hx
    have := B.1.2; simp only; omega
  · intro i hi
    exact ((valid_iff.1 h) ⟨i, hi⟩).nb_eq fun c => mem_row_toS (i := ⟨i, hi⟩)
  · have := ((valid_iff.1 h) o.1).le o.2
    simp only [Sigma.eta] at this
    exact mem_toS.2 ⟨o, by rw [ho.1]; rfl, h0.le, by omega⟩
  · intro c hx
    obtain ⟨B, h1, h2, _⟩ := mem_toS.1 hx
    have := h.o_le ho (B := B) (by omega); omega

theorem toS_inj {v v' : Co l → ℤ} (h : Valid v) (h' : Valid v') (e : toS v = toS v') : v = v' := by
  have key := fun i => ((valid_iff.1 h) i).unique ((valid_iff.1 h') i) fun c => by
    rw [← mem_row_toS, ← mem_row_toS, e]
  funext ⟨⟨i, j⟩, z⟩
  cases z
  · exact congrFun (key i).1 j
  · exact congrFun (key i).2 j

theorem toS_surj {S : Finset Cell} (h : Shape S l) {o : Bar l} (ho : IsO o) :
    ∃ v : Co l → ℤ, Valid v ∧ v (o, false) = 0 ∧ toS v = S := by
  have := fun i : Fin l.length => exists_chain (l[i.1]'i.2) (row S i.1) (h.bars i.1 i.2)
  choose s e hc hm using this
  let v : Co l → ℤ := fun x => if x.2 then e x.1.1 x.1.2 else s x.1.1 x.1.2
  have hv : Valid v := valid_iff.2 fun i => ⟨(hc i).le, (hc i).sep⟩
  have hS : toS v = S := by
    ext ⟨r, c⟩
    rw [mem_toS]
    constructor
    · rintro ⟨⟨i, j⟩, h1, h2⟩
      have := mem_row.1 ((hm i c).2 ⟨j, h2⟩)
      simp only at h1; rwa [h1] at this
    · intro hx
      have h1 := h.rows _ hx
      simp only at h1
      have e1 : ((r.toNat : ℕ) : ℤ) = r := by omega
      obtain ⟨j, hj⟩ := (hm ⟨r.toNat, by omega⟩ c).1 (mem_row.2 (by simp only [e1]; exact hx))
      exact ⟨⟨⟨r.toNat, by omega⟩, j⟩, e1, hj⟩
  refine ⟨v, hv, ?_, hS⟩
  have hle := (hc o.1).le o.2
  have h1 : (0, v (o, false)) ∈ S := by
    rw [← hS]; exact mem_toS.2 ⟨o, by rw [ho.1]; rfl, le_rfl, hle⟩
  have h2 := h.anch.2 _ h1
  obtain ⟨B, h3, h4, _⟩ := mem_toS.1 (hS ▸ h.anch.1 : ((0 : ℤ), (0 : ℤ)) ∈ toS v)
  have := hv.o_le ho (B := B) (by omega)
  omega

/-- **Shapes are endpoint choices.** -/
noncomputable def coEquiv (hne : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) {o : Bar l} (ho : IsO o) :
    {v : Co l → ℤ // (Valid v ∧ v (o, false) = 0) ∧ ConnB (Tv v)} ≃
      {S : Finset Cell // Shape S l} :=
  Equiv.ofBijective (fun v => ⟨toS v.1, toS_shape v.2.1.1 hne hpos ho v.2.1.2 v.2.2⟩)
    ⟨fun v w h => Subtype.ext (toS_inj v.2.1.1 w.2.1.1 (congrArg Subtype.val h)), fun ⟨S, hS⟩ => by
      obtain ⟨v, h1, h2, h3⟩ := toS_surj hS ho
      exact ⟨⟨v, ⟨h1, h2⟩, (conn_iff h1).1 (h3 ▸ hS.conn)⟩, Subtype.ext h3⟩⟩

end Gaps
