import Gaps.Polyomino

/-!
# The smallest polyominoes with `k` gaps

`exists_iff`: there is a polyomino with `n` cells and `k` gaps exactly when `k + 1 ≤ n` and
`8 k ≤ (n - k - 1) ^ 2`. `smallest_size` says the same with a square root: the smallest number of
cells is `k + 1 + ⌈2 √(2 k)⌉`.

Lower bound: a connected set of `n` cells has at least `n - 1` pairs of neighbouring cells, so
(horizontal bars) + (vertical bars) `≤ n + 1` (`bars_add_vbars`); and `k` gaps do not fit into a box
that is too small (`bars_box`). Upper bound: a comb.
-/

namespace Gaps

/-- Vertical bars: cells whose upper neighbour is missing. -/
def vbarCount (S : Finset Cell) : ℕ := (S.filter fun x => (x.1 - 1, x.2) ∉ S).card

theorem rowCount_le_barCount (S : Finset Cell) : rowCount S ≤ barCount S := by
  refine le_trans (Finset.card_le_card (t := (S.filter fun x => (x.1, x.2 - 1) ∉ S).image Prod.fst)
    fun r hr => ?_) Finset.card_image_le
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image (S.filter fun z => z.1 = x.1) Prod.snd
    ⟨x, by simp [hx]⟩
  rw [Finset.mem_filter] at hy
  refine Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy.1, fun h => ?_⟩, hy.2⟩
  have := hmin (y.1, y.2 - 1) (Finset.mem_filter.2 ⟨h, hy.2⟩)
  simp only at this; omega

/-- A connected set of `n` cells has at least `n - 1` pairs of neighbours. -/
theorem bars_add_vbars {S : Finset Cell} (h : IsPolyomino S) :
    barCount S + vbarCount S ≤ S.card + 1 := by
  classical
  let G : SimpleGraph S :=
    { Adj := fun x y => Adj2 x.1 y.1
      symm := ⟨fun x y h => Adj2.symm _ _ h⟩
      loopless := ⟨fun x h => by unfold Adj2 at h; omega⟩ }
  have hG : G.Connected := by
    obtain ⟨⟨a, ha⟩, hc⟩ := h
    have : Nonempty S := ⟨⟨a, ha⟩⟩
    refine ⟨fun x y => ?_⟩
    have key : ∀ z, Conn Adj2 (S : Set Cell) x.1 z → ∃ hz : z ∈ S, G.Reachable x ⟨z, hz⟩ := by
      intro z hz
      induction hz with
      | refl => exact ⟨x.2, SimpleGraph.Reachable.refl _⟩
      | @tail u v _ huv ih =>
        obtain ⟨hu, hr⟩ := ih
        exact ⟨huv.2.1, hr.trans (SimpleGraph.Adj.reachable (show Adj2 u v from huv.2.2))⟩
    exact (key y.1 (hc x.1 x.2 y.1 y.2)).2
  let E : Finset (Sym2 Cell) :=
    (S.filter fun x => ¬ (x.1, x.2 - 1) ∉ S).image (fun x => s((x.1, x.2 - 1), x)) ∪
    (S.filter fun x => ¬ (x.1 - 1, x.2) ∉ S).image (fun x => s((x.1 - 1, x.2), x))
  have hE : ∀ e : Sym2 S, e ∈ G.edgeSet → Sym2.map Subtype.val e ∈ E := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro hxy
      have hxy : Adj2 x.1 y.1 := hxy
      obtain ⟨⟨a, b⟩, hx⟩ := x
      obtain ⟨⟨c, d⟩, hy⟩ := y
      simp only [Adj2] at hxy
      simp only [Sym2.map_mk, E, Finset.mem_union, Finset.mem_image, Finset.mem_filter, not_not]
      rcases hxy with ⟨rfl, hd | hd⟩ | ⟨rfl, hd | hd⟩
      · refine Or.inl ⟨(a, d), ⟨hy, ?_⟩, ?_⟩ <;> rw [show d - 1 = b by omega]; exact hx
      · refine Or.inl ⟨(a, b), ⟨hx, ?_⟩, ?_⟩ <;> rw [show b - 1 = d by omega]
        · exact hy
        · exact Sym2.eq_swap
      · refine Or.inr ⟨(c, b), ⟨hy, ?_⟩, ?_⟩ <;> rw [show c - 1 = a by omega]; exact hx
      · refine Or.inr ⟨(a, b), ⟨hx, ?_⟩, ?_⟩ <;> rw [show a - 1 = c by omega]
        · exact hy
        · exact Sym2.eq_swap
  have h1 := hG.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ E.card := by
    refine (Nat.card_le_card_of_injective
      (fun e : G.edgeSet => (⟨Sym2.map Subtype.val e.1, hE e.1 e.2⟩ : E)) fun a b hab =>
        Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val hab))).trans_eq ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have h3 : E.card ≤ _ := (Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le Finset.card_image_le)
  have h4 := Finset.card_filter_add_card_filter_not (s := S) fun x => (x.1, x.2 - 1) ∉ S
  have h5 := Finset.card_filter_add_card_filter_not (s := S) fun x => (x.1 - 1, x.2) ∉ S
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h1
  unfold barCount vbarCount
  omega

/-- Neighbouring columns of the box around a polyomino are joined by two neighbouring cells. -/
theorem exists_cross_col {S : Finset Cell} (h : IsPolyomino S) {u v : Cell} (hu : u ∈ S)
    (hv : v ∈ S) {c : ℤ} (h1 : u.2 ≤ c) (h2 : c < v.2) : ∃ r, (r, c) ∈ S ∧ (r, c + 1) ∈ S := by
  obtain ⟨s, hs, hs1, t, ht, ht1, hst⟩ := exists_crossing (P := {x : Cell | x.2 ≤ c}) h.2
    (x := u) (y := v) hu h1 hv (by simp only [Set.mem_ofPred_eq]; omega)
  simp only [Set.mem_ofPred_eq] at hs1 ht1
  unfold Adj2 at hst
  have e : s = (s.1, c) ∧ t = (s.1, c + 1) :=
    ⟨Prod.ext rfl (by simp only; omega), Prod.ext (by simp only; omega) (by simp only; omega)⟩
  refine ⟨s.1, ?_, ?_⟩
  · rw [← e.1]; exact hs
  · rw [← e.2]; exact ht

/-- In a box with `R` rows and `d + 1` columns there are at most `(R - 1) ⌊d / 2⌋` gaps, and there
are at least `d + 1` vertical bars. -/
theorem bars_box {S : Finset Cell} (h : IsPolyomino S) : ∃ d : ℕ, d + 1 ≤ vbarCount S ∧
    barCount S + d / 2 ≤ rowCount S + rowCount S * (d / 2) := by
  classical
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image S Prod.snd h.1
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image S Prod.snd h.1
  obtain ⟨d, hd⟩ := Int.le.dest (hmin v hv)
  refine ⟨d, ?_, ?_⟩
  · have e : d + 1 = (Finset.Icc u.2 v.2).card := by rw [Int.card_Icc]; omega
    rw [e]
    refine le_trans (Finset.card_le_card
      (t := (S.filter fun x => (x.1 - 1, x.2) ∉ S).image Prod.snd) fun c hc => ?_)
      Finset.card_image_le
    rw [Finset.mem_Icc] at hc
    obtain ⟨x, hx, hxc⟩ : ∃ x ∈ S, x.2 = c := by
      rcases eq_or_lt_of_le hc.2 with rfl | hlt
      · exact ⟨v, hv, rfl⟩
      · obtain ⟨r, hr, _⟩ := exists_cross_col h hu hv hc.1 hlt
        exact ⟨_, hr, rfl⟩
    obtain ⟨y, hy, hym⟩ := Finset.exists_min_image (S.filter fun z => z.2 = c) Prod.fst
      ⟨x, by simp [hx, hxc]⟩
    rw [Finset.mem_filter] at hy
    refine Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨hy.1, fun h => ?_⟩, hy.2⟩
    have := hym (y.1 - 1, y.2) (Finset.mem_filter.2 ⟨h, hy.2⟩)
    simp only at this; omega
  · set m := d / 2 with hm
    let B := S.filter fun x => (x.1, x.2 - 1) ∉ S
    let p : Cell → Prop := fun x => ∃ z ∈ S, z.1 = x.1 ∧ z.2 < x.2
    have hsplit : (B.filter p).card + (B.filter fun x => ¬ p x).card = barCount S :=
      Finset.card_filter_add_card_filter_not p
    have hinit : (B.filter fun x => ¬ p x).card ≤ rowCount S := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) fun x hx y hy hxy => ?_
      · have hx := (Finset.mem_filter.1 (Finset.mem_filter.1 hx).1).1
        exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)
      · have hx := Finset.mem_filter.1 hx
        have hy := Finset.mem_filter.1 hy
        have hxS := (Finset.mem_filter.1 hx.1).1
        have hyS := (Finset.mem_filter.1 hy.1).1
        have a1 : ¬ y.2 < x.2 := fun hlt => hx.2 ⟨y, hyS, hxy.symm, hlt⟩
        have a2 : ¬ x.2 < y.2 := fun hlt => hy.2 ⟨x, hxS, hxy, hlt⟩
        exact Prod.ext hxy (by omega)
    have hcr : ∀ i : ℕ, ∃ r, i < m → (r, v.2 - 2 * i - 2) ∈ S ∧ (r, v.2 - 2 * i - 1) ∈ S := by
      intro i
      by_cases hi : i < m
      · obtain ⟨r, h1, h2⟩ := exists_cross_col h hu hv (c := v.2 - 2 * i - 2) (by omega) (by omega)
        exact ⟨r, fun _ => ⟨h1, by rwa [show v.2 - 2 * (i : ℤ) - 1 = v.2 - 2 * i - 2 + 1 by ring]⟩⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose r hr using hcr
    let g : Cell → ℤ × ℕ := fun x => (x.1, ((v.2 - x.2) / 2).toNat)
    have hinfo : ∀ x ∈ B.filter p, x ∈ S ∧ (x.1, x.2 - 1) ∉ S ∧ u.2 + 2 ≤ x.2 ∧ x.2 ≤ v.2 := by
      intro x hx
      obtain ⟨hxB, z, hz, hz1, hz2⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxS, hxl⟩ := Finset.mem_filter.1 hxB
      have a1 := hmin z hz
      have a2 := hmax x hxS
      refine ⟨hxS, hxl, ?_, a2⟩
      by_contra hlt
      apply hxl
      have : z = (x.1, x.2 - 1) := Prod.ext hz1 (by simp only; omega)
      rw [← this]; exact hz
    have hg : ((B.filter p).image g).card = (B.filter p).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      obtain ⟨xS, xl, x1, x2⟩ := hinfo x hx
      obtain ⟨yS, yl, y1, y2⟩ := hinfo y hy
      simp only [g, Prod.mk.injEq] at hxy
      obtain ⟨e1, e2⟩ := hxy
      refine Prod.ext e1 ?_
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact yl (by rw [← e1, show y.2 - 1 = x.2 by omega]; exact xS)
      · exact xl (by rw [e1, show x.2 - 1 = y.2 by omega]; exact yS)
    let J : Finset (ℤ × ℕ) := (Finset.range m).image fun i => (r i, i)
    have hJ : J.card = m := by
      rw [Finset.card_image_of_injective _ fun i j hij => (Prod.mk.inj hij).2, Finset.card_range]
    have hdis : Disjoint ((B.filter p).image g) J := by
      rw [Finset.disjoint_left]
      rintro q hq hqJ
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨i, hi, hxi⟩ := Finset.mem_image.1 hqJ
      obtain ⟨xS, xl, x1, x2⟩ := hinfo x hx
      obtain ⟨c1, c2⟩ := hr i (Finset.mem_range.1 hi)
      simp only [g, Prod.mk.injEq] at hxi
      obtain ⟨e1, e2⟩ := hxi
      rw [e1] at c1 c2
      have : x.2 = v.2 - 2 * i - 1 ∨ x.2 = v.2 - 2 * i := by omega
      rcases this with h | h
      · exact xl (by rw [h, show v.2 - 2 * (i : ℤ) - 1 - 1 = v.2 - 2 * i - 2 by ring]; exact c1)
      · exact xl (by rw [h]; exact c2)
    have hsub : (B.filter p).image g ∪ J ⊆ S.image Prod.fst ×ˢ Finset.range m := by
      intro q hq
      rw [Finset.mem_product, Finset.mem_range]
      rcases Finset.mem_union.1 hq with hq | hq
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
        obtain ⟨xS, xl, x1, x2⟩ := hinfo x hx
        exact ⟨Finset.mem_image_of_mem _ xS, by simp only [g]; omega⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
        have hi := Finset.mem_range.1 hi
        exact ⟨Finset.mem_image.2 ⟨_, (hr i hi).1, rfl⟩, hi⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, hg, hJ, Finset.card_product, Finset.card_range] at hc
    have : (S.image Prod.fst).card = rowCount S := rfl
    rw [this] at hc
    omega

theorem gaps_bound {S : Finset Cell} (h : IsPolyomino S) :
    gaps S + 1 ≤ S.card ∧ 8 * gaps S ≤ (S.card - gaps S - 1) ^ 2 := by
  obtain ⟨d, h1, h2⟩ := bars_box h
  have h3 := bars_add_vbars h
  have h4 := rowCount_le_barCount S
  have h5 : 1 ≤ rowCount S := Finset.card_pos.2 (h.1.image _)
  obtain ⟨R, hR⟩ := Nat.exists_eq_add_of_le h5
  have hk : barCount S = rowCount S + gaps S := by unfold gaps; omega
  set k := gaps S
  set m := d / 2 with hm
  have h6 : k ≤ R * m := by rw [hk, hR] at h2; nlinarith
  obtain ⟨t, ht⟩ : ∃ t, S.card = k + 1 + (R + 2 * m) + t := Nat.exists_eq_add_of_le (by omega)
  refine ⟨by omega, ?_⟩
  rw [show S.card - k - 1 = R + 2 * m + t by omega]
  have h7 : 8 * (R * m) ≤ (R + 2 * m) ^ 2 := by
    zify; nlinarith [sq_nonneg ((R : ℤ) - 2 * m)]
  calc 8 * k ≤ 8 * (R * m) := by omega
    _ ≤ (R + 2 * m) ^ 2 := h7
    _ ≤ (R + 2 * m + t) ^ 2 := Nat.pow_le_pow_left (by omega) 2

/-! ### Combs -/

/-- A row of `2 m + 1` cells, a first tooth with `h` cells, and `k` more cells that fill the other
`m` teeth one after the other. -/
def comb (m h k : ℕ) : Finset Cell :=
  ((Finset.range (2 * m + 1)).image fun j : ℕ => (((0 : ℤ), (j : ℤ)) : Cell)) ∪
  (((Finset.range h).image fun i : ℕ => (((i : ℤ) + 1, (0 : ℤ)) : Cell)) ∪
  ((Finset.range k).image fun t : ℕ =>
    ((((t % h : ℕ) : ℤ) + 1, 2 * ((t / h : ℕ) : ℤ) + 2) : Cell)))

theorem tooth_iff {h k : ℕ} (hh : k = 0 ∨ 0 < h) {x : Cell} :
    (∃ t < k, (((t % h : ℕ) : ℤ) + 1, 2 * ((t / h : ℕ) : ℤ) + 2) = x) ↔
      ∃ q a : ℕ, a < h ∧ h * q + a < k ∧ x = ((a : ℤ) + 1, 2 * (q : ℤ) + 2) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h0 : 0 < h := hh.resolve_left (by omega)
    exact ⟨t / h, t % h, Nat.mod_lt _ h0, by rw [Nat.div_add_mod]; exact ht, rfl⟩
  · rintro ⟨q, a, ha, hk, rfl⟩
    refine ⟨h * q + a, hk, ?_⟩
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha,
      Nat.add_zero]

theorem mem_comb {m h k : ℕ} (hh : k = 0 ∨ 0 < h) {x : Cell} : x ∈ comb m h k ↔
    (∃ j < 2 * m + 1, (((0 : ℤ), (j : ℤ)) : Cell) = x) ∨
    (∃ i < h, (((i : ℤ) + 1, (0 : ℤ)) : Cell) = x) ∨
    ∃ q a : ℕ, a < h ∧ h * q + a < k ∧ x = ((a : ℤ) + 1, 2 * (q : ℤ) + 2) := by
  rw [← tooth_iff hh]
  simp only [comb, Finset.mem_union, Finset.mem_image, Finset.mem_range]

theorem comb_parts (h k : ℕ) (T : Finset ℕ) :
    ((T.image fun j : ℕ => (((0 : ℤ), (j : ℤ)) : Cell)) ∪
    (((Finset.range h).image fun i : ℕ => (((i : ℤ) + 1, (0 : ℤ)) : Cell)) ∪
    ((Finset.range k).image fun t : ℕ =>
      ((((t % h : ℕ) : ℤ) + 1, 2 * ((t / h : ℕ) : ℤ) + 2) : Cell)))).card = T.card + (h + k) := by
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_image_of_injOn, Finset.card_range,
    Finset.card_range]
  · intro s hs t ht hst
    simp only [Prod.mk.injEq] at hst
    have e1 : s % h = t % h := by omega
    have e2 : s / h = t / h := by omega
    rw [← Nat.div_add_mod s h, ← Nat.div_add_mod t h, e1, e2]
  · intro a b hab
    simp only [Prod.mk.injEq] at hab; omega
  · intro a b hab
    simp only [Prod.mk.injEq] at hab; omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hx'
    generalize t / h = q at ht
    simp only [Prod.mk.injEq] at ht; omega
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hx' with hx' | hx' <;> obtain ⟨t, _, ht⟩ := Finset.mem_image.1 hx' <;>
      simp only [Prod.mk.injEq] at ht <;> omega

theorem comb_card (m h k : ℕ) : (comb m h k).card = 2 * m + 1 + (h + k) := by
  rw [comb, comb_parts h k, Finset.card_range]

theorem comb_isPolyomino {m h k : ℕ} (hk : k ≤ h * m) : IsPolyomino (comb m h k) := by
  have hh : k = 0 ∨ 0 < h := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · left; simpa using hk
    · exact Or.inr h0
  have hA : ∀ j < 2 * m + 1, (((0 : ℤ), (j : ℤ)) : Cell) ∈ comb m h k :=
    fun j hj => (mem_comb hh).2 (Or.inl ⟨j, hj, rfl⟩)
  have hB : ∀ i < h, (((i : ℤ) + 1, (0 : ℤ)) : Cell) ∈ comb m h k :=
    fun i hi => (mem_comb hh).2 (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  have hC : ∀ q a : ℕ, a < h → h * q + a < k →
      (((a : ℤ) + 1, 2 * (q : ℤ) + 2) : Cell) ∈ comb m h k :=
    fun q a h1 h2 => (mem_comb hh).2 (Or.inr (Or.inr ⟨q, a, h1, h2, rfl⟩))
  let o : Cell := (0, 0)
  have ho : o ∈ comb m h k := by simpa using hA 0 (by omega)
  have cA : ∀ j < 2 * m + 1, Conn Adj2 (comb m h k : Set Cell) o (0, (j : ℤ)) := by
    intro j
    induction j with
    | zero => intro _; simpa using Conn.refl
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans (Conn.single (hA j (by omega)) (hA (j + 1) hj) ?_)
      exact Or.inl ⟨rfl, Or.inl (by push_cast; rfl)⟩
  have cB : ∀ i < h, Conn Adj2 (comb m h k : Set Cell) o ((i : ℤ) + 1, 0) := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact Conn.single ho (hB 0 hi) (Or.inr ⟨rfl, Or.inl (by simp [o])⟩)
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans (Conn.single (hB i (by omega)) (hB (i + 1) hi) ?_)
      exact Or.inr ⟨rfl, Or.inl (by push_cast; rfl)⟩
  have cC : ∀ q a : ℕ, a < h → h * q + a < k →
      Conn Adj2 (comb m h k : Set Cell) o ((a : ℤ) + 1, 2 * (q : ℤ) + 2) := by
    intro q a
    induction a with
    | zero =>
      intro h1 h2
      have hq : q < m := lt_of_mul_lt_mul_left (by omega : h * q < h * m) (Nat.zero_le h)
      have e : (((0 : ℤ), ((2 * q + 2 : ℕ) : ℤ)) : Cell) = (0, 2 * (q : ℤ) + 2) := by push_cast; rfl
      have h3 := cA (2 * q + 2) (by omega)
      have h4 := hA (2 * q + 2) (by omega)
      rw [e] at h3 h4
      exact h3.trans (Conn.single h4 (hC q 0 h1 h2) (Or.inr ⟨rfl, Or.inl (by simp)⟩))
    | succ a ih =>
      intro h1 h2
      refine (ih (by omega) (by omega)).trans
        (Conn.single (hC q a (by omega) (by omega)) (hC q (a + 1) h1 h2) ?_)
      exact Or.inr ⟨rfl, Or.inl (by push_cast; rfl)⟩
  have key : ∀ x ∈ (comb m h k : Set Cell), Conn Adj2 (comb m h k : Set Cell) o x := by
    intro x hx
    rcases (mem_comb hh).1 (Finset.mem_coe.1 hx) with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨q, a, h1, h2, rfl⟩
    · exact cA j hj
    · exact cB i hi
    · exact cC q a h1 h2
  exact ⟨⟨o, ho⟩, fun x hx y hy => ((key x hx).symm Adj2.symm).trans (key y hy)⟩

theorem comb_gaps {m h k : ℕ} (hk : k ≤ h * m) : gaps (comb m h k) = k := by
  have hh : k = 0 ∨ 0 < h := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · left; simpa using hk
    · exact Or.inr h0
  have h1 : barCount (comb m h k) = 1 + (h + k) := by
    have e := comb_parts h k {0}
    rw [Finset.card_singleton] at e
    rw [barCount, ← e]
    congr 1
    ext x
    rw [Finset.mem_filter, mem_comb hh, mem_comb hh]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
    rw [tooth_iff hh]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩ | hx | hx, hn⟩
      · refine Or.inl ⟨0, rfl, ?_⟩
        by_contra hne
        refine hn (Or.inl ⟨j - 1, by omega, ?_⟩)
        have : j ≠ 0 := by rintro rfl; exact hne rfl
        exact Prod.ext rfl (by simp only; omega)
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    · rintro (⟨j, rfl, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨q, a, ha, hq, rfl⟩)
      · refine ⟨Or.inl ⟨0, by omega, rfl⟩, ?_⟩
        rintro (⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨q, a, _, _, e⟩) <;> simp only [Prod.mk.injEq] at e <;> omega
      · refine ⟨Or.inr (Or.inl ⟨i, hi, rfl⟩), ?_⟩
        rintro (⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨q, a, _, _, e⟩) <;> simp only [Prod.mk.injEq] at e <;> omega
      · refine ⟨Or.inr (Or.inr ⟨q, a, ha, hq, rfl⟩), ?_⟩
        rintro (⟨j, _, e⟩ | ⟨j, _, e⟩ | ⟨q, a, _, _, e⟩) <;> simp only [Prod.mk.injEq] at e <;> omega
  have h2 : rowCount (comb m h k) = h + 1 := by
    have : (comb m h k).image Prod.fst = (Finset.range (h + 1)).image fun i : ℕ => (i : ℤ) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases (mem_comb hh).1 hx with ⟨j, _, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨q, a, ha, _, rfl⟩
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨i + 1, by omega, by push_cast; rfl⟩
        · exact ⟨a + 1, by omega, by push_cast; rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases i with _ | i
        · exact ⟨(0, 0), (mem_comb hh).2 (Or.inl ⟨0, by omega, rfl⟩), rfl⟩
        · exact ⟨((i : ℤ) + 1, 0), (mem_comb hh).2 (Or.inr (Or.inl ⟨i, by omega, rfl⟩)),
            by push_cast; rfl⟩
    rw [rowCount, this, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  rw [gaps, h1, h2]; omega

/-! ### The answer -/

theorem comb_fits {k s : ℕ} (h : 8 * k ≤ s ^ 2) :
    2 * ((s + 1) / 4) ≤ s ∧ k ≤ (s - 2 * ((s + 1) / 4)) * ((s + 1) / 4) := by
  refine ⟨by omega, ?_⟩
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ s = 4 * q + r := ⟨s / 4, s % 4, by omega, by omega⟩
  interval_cases r
  · rw [show (4 * q + 0 + 1) / 4 = q by omega, show 4 * q + 0 - 2 * q = 2 * q by omega]; nlinarith
  · rw [show (4 * q + 1 + 1) / 4 = q by omega, show 4 * q + 1 - 2 * q = 2 * q + 1 by omega]
    by_contra hc; nlinarith
  · rw [show (4 * q + 2 + 1) / 4 = q by omega, show 4 * q + 2 - 2 * q = 2 * q + 2 by omega]
    by_contra hc; nlinarith
  · rw [show (4 * q + 3 + 1) / 4 = q + 1 by omega,
      show 4 * q + 3 - 2 * (q + 1) = 2 * q + 1 by omega]
    by_contra hc; nlinarith

/-- **Which sizes and gap numbers occur together.** -/
theorem exists_iff (k n : ℕ) : (∃ S, IsPolyomino S ∧ S.card = n ∧ gaps S = k) ↔
    k + 1 ≤ n ∧ 8 * k ≤ (n - k - 1) ^ 2 := by
  constructor
  · rintro ⟨S, hS, rfl, rfl⟩; exact gaps_bound hS
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := comb_fits h2
    refine ⟨comb ((n - k - 1 + 1) / 4) (n - k - 1 - 2 * ((n - k - 1 + 1) / 4)) k,
      comb_isPolyomino h4, ?_, comb_gaps h4⟩
    rw [comb_card]; omega

/-- **The smallest polyominoes with `k` gaps** have `k + 1 + ⌈2 √(2 k)⌉` cells. -/
theorem smallest_size (k : ℕ) :
    IsLeast {n | ∃ S, IsPolyomino S ∧ S.card = n ∧ gaps S = k}
      (k + 1 + ⌈2 * Real.sqrt (2 * k)⌉₊) := by
  have hs : (2 * Real.sqrt (2 * k)) ^ 2 = 8 * k := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  constructor
  · refine (exists_iff _ _).2 ⟨by omega, ?_⟩
    rw [show k + 1 + ⌈2 * Real.sqrt (2 * k)⌉₊ - k - 1 = ⌈2 * Real.sqrt (2 * k)⌉₊ by omega]
    have h1 := Nat.le_ceil (2 * Real.sqrt (2 * (k : ℝ)))
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [hs] at h2
    exact_mod_cast h2
  · intro n hn
    obtain ⟨h1, h2⟩ := (exists_iff _ _).1 hn
    have h3 : ⌈2 * Real.sqrt (2 * (k : ℝ))⌉₊ ≤ n - k - 1 := by
      refine Nat.ceil_le.2 (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [hs]; exact_mod_cast h2
    omega

end Gaps
