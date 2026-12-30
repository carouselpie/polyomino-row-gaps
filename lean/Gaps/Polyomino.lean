import Gaps.Recursion

/-!
# Theorem 2 (a), (b), for polyominoes up to translation

Nothing in the statement of `theorem2_rational` refers to automata, shapes or anchors: a
polyomino is a nonempty connected finite set of cells of `ℤ × ℤ`, two of them are the same if one
is a translate of the other, and the number of gaps is (number of bars) - (number of rows).
-/

namespace Gaps
open PowerSeries

/-- A nonempty finite set of cells, connected through shared edges. -/
def IsPolyomino (S : Finset Cell) : Prop := S.Nonempty ∧ Connected Adj2 (S : Set Cell)

/-- Bars: cells `(r, c)` whose left neighbour `(r, c - 1)` is missing. -/
def barCount (S : Finset Cell) : ℕ := (S.filter fun x => (x.1, x.2 - 1) ∉ S).card
/-- The number of nonempty rows. -/
def rowCount (S : Finset Cell) : ℕ := (S.image Prod.fst).card
/-- (number of bars) - (number of rows). -/
def gaps (S : Finset Cell) : ℕ := barCount S - rowCount S

/-- Translation. -/
def translation : Setoid {S : Finset Cell // IsPolyomino S} where
  r S S' := ∃ a b, S'.1 = tr a b S.1
  iseqv :=
    { refl := fun S => ⟨0, 0, by simp⟩
      symm := fun {S S'} ⟨a, b, h⟩ => ⟨-a, -b, by rw [h, tr_tr]; simp⟩
      trans := fun {S S' S''} ⟨a, b, h⟩ ⟨a', b', h'⟩ => ⟨a' + a, b' + b, by rw [h', h, tr_tr]⟩ }

/-- The number of polyominoes with `n` cells and `k` gaps, up to translation. -/
noncomputable def count (k n : ℕ) : ℕ :=
  Nat.card {c : Quotient translation // ∃ S, Quotient.mk translation S = c ∧
    S.1.card = n ∧ gaps S.1 = k}

theorem Shape.isPolyomino {S : Finset Cell} {l : List ℕ} (h : Shape S l) : IsPolyomino S :=
  ⟨⟨_, h.anch.1⟩, h.conn⟩

theorem sum_sub_one {l : List ℕ} (h : ∀ a ∈ l, 1 ≤ a) : gp l + l.length = l.sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have h1 := ih fun b hb => h b (by simp [hb])
    have h2 := h a (by simp)
    rw [gp_cons, List.length_cons, List.sum_cons]; omega

theorem Shape.gaps_eq {S : Finset Cell} {l : List ℕ} (h : Shape S l) : gaps S = gp l := by
  have h1 : rowCount S = l.length := by
    have : S.image Prod.fst = (Finset.range l.length).image fun i : ℕ => (i : ℤ) := by
      ext r
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have := h.rows x hx
        exact ⟨x.1.toNat, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨c, hc⟩ := h.row_nonempty hi
        exact ⟨_, mem_row.1 hc, rfl⟩
    rw [rowCount, this, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have h2 : barCount S = l.sum := by
    have hmap : ∀ x ∈ S.filter (fun x => (x.1, x.2 - 1) ∉ S), x.1.toNat ∈ Finset.range l.length :=
      fun x hx => by
        have := h.rows x (Finset.mem_filter.1 hx).1
        rw [Finset.mem_range]; omega
    rw [barCount, Finset.card_eq_sum_card_fiberwise hmap]
    have e : ∀ i ∈ Finset.range l.length,
        ((S.filter fun x => (x.1, x.2 - 1) ∉ S).filter fun x => x.1.toNat = i).card
          = l.getD i 0 := by
      intro i hi
      have hi := Finset.mem_range.1 hi
      rw [List.getD_eq_getElem _ _ hi, ← h.bars i hi, nb]
      refine Finset.card_bij (fun x _ => x.2) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        (fun c hc => ?_)
      · simp only [Finset.mem_filter] at hx ⊢
        have hr := h.rows x hx.1.1
        have : x.1 = i := by omega
        rw [mem_row, mem_row, ← this]; exact hx.1
      · simp only [Finset.mem_filter] at hx hy
        have hr := h.rows x hx.1.1; have hr' := h.rows y hy.1.1
        exact Prod.ext (by omega) hxy
      · simp only [Finset.mem_filter, mem_row] at hc
        exact ⟨(i, c), by simp only [Finset.mem_filter]; exact ⟨hc, by simp⟩, rfl⟩
    rw [Finset.sum_congr rfl e]
    clear e hmap h h1
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih, add_comm]; simp
  rw [gaps, h1, h2, ← sum_sub_one h.pos]; omega

theorem gaps_tr (a b : ℤ) (S : Finset Cell) : gaps (tr a b S) = gaps S := by
  have h1 : barCount (tr a b S) = barCount S := by
    symm
    refine Finset.card_bij (fun x _ => (x.1 + a, x.2 + b)) (fun x hx => ?_) (fun x _ y _ h => ?_)
      (fun y hy => ⟨(y.1 - a, y.2 - b), ?_, by simp⟩)
    · simp only [Finset.mem_filter, mem_tr, add_sub_cancel_right] at hx ⊢
      rwa [show x.2 + b - 1 - b = x.2 - 1 by ring]
    · simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
    · simp only [Finset.mem_filter, mem_tr] at hy ⊢
      rwa [show y.2 - b - 1 = y.2 - 1 - b by ring]
  have h2 : rowCount (tr a b S) = rowCount S := by
    symm
    refine Finset.card_bij (fun r _ => r + a) (fun r hr => ?_) (fun r _ s _ h => by simpa using h)
      (fun r hr => ⟨r - a, ?_, by ring⟩)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_image.2 ⟨(x.1 + a, x.2 + b), by simpa using hx, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_image.2 ⟨_, mem_tr.1 hx, rfl⟩
  rw [gaps, gaps, h1, h2]

/-- **Lemma 1 and anchoring.** Every polyomino has a translate that has a shape. In particular
its nonempty rows are consecutive. -/
theorem exists_shape {S : Finset Cell} (h : IsPolyomino S) : ∃ a b l, Shape (tr a b S) l := by
  obtain ⟨hne, hc⟩ := h
  have hI : (S.image Prod.fst).Nonempty := hne.image _
  set r := (S.image Prod.fst).min' hI with hr
  set z := (S.image Prod.fst).max' hI with hz
  have hmin : ∀ x ∈ S, r ≤ x.1 := fun x hx => Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  have hmax : ∀ x ∈ S, x.1 ≤ z := fun x hx => Finset.le_max' _ _ (Finset.mem_image_of_mem _ hx)
  obtain ⟨u, hu, hur⟩ := Finset.mem_image.1 (Finset.min'_mem _ hI)
  obtain ⟨v, hv, hvz⟩ := Finset.mem_image.1 (Finset.max'_mem _ hI)
  rw [← hr] at hur; rw [← hz] at hvz
  have hrow : (row S r).Nonempty := ⟨u.2, by rw [mem_row, ← hur]; exact hu⟩
  set p := (row S r).min' hrow with hp
  have hrz : r ≤ z := by have := hmax u hu; omega
  let l := (List.range (z - r + 1).toNat).map fun i : ℕ => nb (row (tr (-r) (-p) S) i)
  have hlen : l.length = (z - r + 1).toNat := by simp [l]
  have hpos : ∀ T : Finset ℤ, T.Nonempty → 1 ≤ nb T := fun T hT =>
    Finset.card_pos.2 ⟨T.min' hT, Finset.mem_filter.2 ⟨T.min'_mem hT, fun h => by
      have := T.min'_le _ h; omega⟩⟩
  refine ⟨-r, -p, l, ?_, fun a ha => ?_, fun x hx => ?_, fun i hi => by simp [l], connected_tr hc,
    ?_, fun c hc => ?_⟩
  · rw [← List.length_pos_iff, hlen]; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    apply hpos
    suffices ∃ x ∈ S, x.1 = r + i by
      obtain ⟨x, hx, hxi⟩ := this
      refine ⟨x.2 - p, ?_⟩
      rw [mem_row, mem_tr]
      have e : (((i : ℤ), x.2 - p).1 - -r, ((i : ℤ), x.2 - p).2 - -p) = x :=
        Prod.ext (by simp only; omega) (by simp only; ring)
      rw [e]; exact hx
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨u, hu, by rw [hur]; simp⟩
    · obtain ⟨s, _, hs1, t, ht, ht1, hst⟩ := exists_crossing (P := {x : Cell | x.1 < r + i})
        hc (x := u) (y := v) hu (by simp only [Set.mem_ofPred_eq]; omega) hv
        (by simp only [Set.mem_ofPred_eq]; omega)
      simp only [Set.mem_ofPred_eq] at hs1 ht1
      exact ⟨t, ht, by unfold Adj2 at hst; omega⟩
  · rw [mem_tr] at hx
    have h1 := hmin _ hx; have h2 := hmax _ hx
    simp only at h1 h2; omega
  · rw [mem_tr]; simpa using mem_row.1 ((row S r).min'_mem hrow)
  · rw [mem_tr] at hc
    have := (row S r).min'_le (c - -p) (by rw [mem_row]; simpa using hc)
    rw [← hp] at this; omega

theorem Shape.tr_eq {S : Finset Cell} {l l' : List ℕ} {a b : ℤ} (h : Shape S l)
    (h' : Shape (tr a b S) l') : a = 0 ∧ b = 0 := by
  have h1 := h'.anch.1
  rw [mem_tr] at h1
  have h2 : (a, b) ∈ tr a b S := by rw [mem_tr]; simpa using h.anch.1
  have r1 := (h.rows _ h1).1; have r2 := (h'.rows _ h2).1
  simp only at r1 r2
  have ha : a = 0 := by omega
  subst ha
  have c1 := h.anch.2 _ (by simpa using h1); have c2 := h'.anch.2 _ h2
  exact ⟨rfl, by omega⟩

/-- Anchored sets are the same as polyominoes up to translation. -/
theorem count_eq (k n : ℕ) : (count k n : ℤ) = coeff n (Lk k) := by
  classical
  have hg := graded_Cls (fun _ => True) k
  rw [Lk, coeff_GF, Finset.sum_const, nsmul_eq_mul, mul_one, count, Nat.cast_inj]
  rw [← Nat.card_eq_finsetCard]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun S : {S // S ∈ fib (fun S : Cls (fun _ => True) k => S.1.card) n} =>
      (⟨Quotient.mk translation ⟨S.1.1, S.1.2.choose_spec.1.isPolyomino⟩, _, rfl,
        (mem_fib hg).1 S.2, by
          have := S.1.2.choose_spec
          rw [this.1.gaps_eq, this.2.2]⟩ :
        {c : Quotient translation // ∃ S, Quotient.mk translation S = c ∧ S.1.card = n ∧
          gaps S.1 = k})) ⟨?_, ?_⟩)
  · rintro ⟨⟨S, hS⟩, h1⟩ ⟨⟨S', hS'⟩, h2⟩ h
    obtain ⟨a, b, e⟩ := Quotient.exact (congrArg Subtype.val h)
    simp only at e
    obtain ⟨l, hl, _⟩ := hS; obtain ⟨l', hl', _⟩ := hS'
    have e' := e
    rw [e] at hl'
    obtain ⟨rfl, rfl⟩ := hl.tr_eq hl'
    rw [tr_zero] at e'
    subst e'; rfl
  · rintro ⟨c, S, rfl, h1, h2⟩
    obtain ⟨a, b, l, hl⟩ := exists_shape S.2
    have hk : gp l = k := by rw [← hl.gaps_eq, gaps_tr, h2]
    refine ⟨⟨⟨tr a b S.1, l, hl, trivial, hk⟩, (mem_fib hg).2 (by simp only [card_tr, h1])⟩,
      Subtype.ext (Quotient.sound ?_)⟩
    exact ⟨-a, -b, by simp only [tr_tr]; simp⟩

/-- **Theorem 2 (a), (b).** For every `k`, the generating function of polyominoes with `k` gaps,
counted by cells up to translation, is rational: multiplied by
`(1 - 5x + 7x² - 4x³)^(k+1) · (Π_{m=1}^{2k+1} (1 - x^m))^e`, for some `e`, it is a polynomial. -/
theorem theorem2_rational (k : ℕ) :
    ∃ (e : ℕ) (N : Polynomial ℤ),
      (mk fun n => (count k n : ℤ)) *
        (((1 - 5 * Polynomial.X + 7 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3) ^ (k + 1) *
          (∏ m ∈ Finset.Icc 1 (2 * k + 1), (1 - Polynomial.X ^ m)) ^ e : Polynomial ℤ) : ℤ⟦X⟧)
        = (N : ℤ⟦X⟧) := by
  have h : (mk fun n => (count k n : ℤ)) = Lk k := by ext n; rw [coeff_mk, count_eq]
  rw [h]; exact Lk_adm k

end Gaps
