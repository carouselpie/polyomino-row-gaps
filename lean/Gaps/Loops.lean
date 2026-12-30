import Gaps.Automaton
import Gaps.Series

/-!
# Proposition A (ii): only root-of-unity poles
-/

namespace Gaps
open PowerSeries

/-! ### Any automaton whose only cycles are self-loops -/

section Generic
variable {Q Λ : Type*}

/-- The words accepted from a state of a deterministic partial automaton. -/
def Lang (acc : Q → Prop) (stp : Q → Λ → Option Q) : Q → List Λ → Prop
  | q, [] => acc q
  | q, a :: w => ∃ q', stp q a = some q' ∧ Lang acc stp q' w

def total (f : Λ → ℕ) (w : List Λ) : ℕ := (w.map f).sum

variable {acc : Q → Prop} {stp : Q → Λ → Option Q} {wt : Λ → ℕ}

theorem length_le_total (h1 : ∀ a, 1 ≤ wt a) (w : List Λ) : w.length ≤ total wt w := by
  induction w with
  | nil => simp
  | cons a w ih => have := h1 a; simp only [total, List.map_cons, List.sum_cons,
      List.length_cons] at *; omega

theorem graded_total [Finite Λ] (h1 : ∀ a, 1 ≤ wt a) : Graded (total wt) := fun n =>
  (List.finite_length_le Λ n).subset fun w (hw : total wt w = n) =>
    hw ▸ length_le_total h1 w

/-- Weighted count of the words accepted from `q`. -/
noncomputable def LF (acc : Q → Prop) (stp : Q → Λ → Option Q) (wt : Λ → ℕ) (q : Q)
    (f : List Λ → ℤ) : ℤ⟦X⟧ :=
  GF (fun w : {w // Lang acc stp q w} => total wt w.1) (fun w => f w.1)

/-- The contribution of the letter `a`. -/
noncomputable def LFs (acc : Q → Prop) (stp : Q → Λ → Option Q) (wt : Λ → ℕ) (q : Q) (a : Λ)
    (f : List Λ → ℤ) : ℤ⟦X⟧ :=
  match stp q a with
  | none => 0
  | some q' => LF acc stp wt q' f

open Classical in
/-- Split a word into its first letter and the rest. -/
theorem LF_eq [Fintype Λ] (h1 : ∀ a, 1 ≤ wt a) (q : Q) (f : List Λ → ℤ) :
    LF acc stp wt q f = (if acc q then C (f []) else 0)
      + ∑ a, X ^ wt a * LFs acc stp wt q a (fun w => f (a :: w)) := by
  have hg : ∀ q, Graded (fun w : {w // Lang acc stp q w} => total wt w.1) :=
    fun q => (graded_total h1).comp_injective Subtype.val_injective
  let T : Λ → Type _ := fun a => {w : List Λ // ∃ q', stp q a = some q' ∧ Lang acc stp q' w}
  have hT : ∀ a, Graded (fun w : T a => wt a + total wt w.1) := fun a n =>
    ((graded_total h1).comp_injective (e := fun w : T a => w.1) Subtype.val_injective
      (n - wt a)).subset fun w (hw : wt a + total wt w.1 = n) => (by omega : total wt w.1 = n - wt a)
  have hU : Graded (fun _ : {u : Unit // acc q} => 0) := fun n => Set.toFinite _
  let e : ({u : Unit // acc q} ⊕ Σ a, T a) ≃ {w // Lang acc stp q w} :=
    { toFun := fun x => match x with
        | .inl u => ⟨[], u.2⟩
        | .inr ⟨a, w⟩ => ⟨a :: w.1, w.2⟩
      invFun := fun w => match w with
        | ⟨[], h⟩ => .inl ⟨(), h⟩
        | ⟨a :: w, h⟩ => .inr ⟨a, w, h⟩
      left_inv := by rintro (⟨⟨⟩, h⟩ | ⟨a, w, h⟩) <;> rfl
      right_inv := by rintro ⟨_ | ⟨a, w⟩, h⟩ <;> rfl }
  have h := GF_equiv (hU.sum (Graded.sigma hT)) e
    (t := fun w => total wt w.1) (g := fun w => f w.1)
    (f := Sum.elim (fun _ => f []) (fun x => f (x.1 :: x.2.1)))
    (by rintro (⟨⟨⟩, h⟩ | ⟨a, w, h⟩) <;> simp [e, total])
    (by rintro (⟨⟨⟩, h⟩ | ⟨a, w, h⟩) <;> rfl)
  rw [LF, ← h, GF_sum hU (Graded.sigma hT)]
  congr 1
  · split_ifs with hq
    · have : Unique {u : Unit // acc q} := ⟨⟨⟨(), hq⟩⟩, fun _ => rfl⟩
      rw [GF_unique]; simp
    · have : IsEmpty {u : Unit // acc q} := ⟨fun u => hq u.2⟩
      exact GF_empty _ _
  · rw [GF_sigma hT]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Sum.elim_inr]
    rw [GF_shift ((graded_total h1).comp_injective (e := fun w : T a => w.1)
      Subtype.val_injective)]
    congr 1
    rcases Option.eq_none_or_eq_some (stp q a) with hs | ⟨q', hs⟩
    · have : IsEmpty (T a) := ⟨fun w => by obtain ⟨_, q', h, _⟩ := w; simp [hs] at h⟩
      simp only [LFs, hs]; exact GF_empty _ _
    · simp only [LFs, hs, LF]
      exact GF_equiv ((graded_total h1).comp_injective (e := fun w : T a => w.1)
        Subtype.val_injective)
        (Equiv.subtypeEquivRight fun w => by simp [hs]) (fun _ => rfl) (fun _ => rfl)

theorem LFs_add (q : Q) (a : Λ) (f g : List Λ → ℤ) :
    LFs acc stp wt q a (fun w => f w + g w) = LFs acc stp wt q a f + LFs acc stp wt q a g := by
  unfold LFs; split
  · simp
  · exact GF_add _ _ _

theorem LFs_const_mul (q : Q) (a : Λ) (c : ℤ) (f : List Λ → ℤ) :
    LFs acc stp wt q a (fun w => c * f w) = C c * LFs acc stp wt q a f := by
  unfold LFs; split
  · simp
  · exact GF_const_mul _ _ _

/-- Solve the equation of one state, given the contributions of everything else. -/
theorem LF_solve [Fintype Λ] {R : ℕ} (h1 : ∀ a, 1 ≤ wt a) (h2 : ∀ a, wt a ≤ R) {q : Q}
    (hl : ∀ a a', stp q a = some q → stp q a' = some q → a = a') {f : List Λ → ℤ}
    (g : Λ → List Λ → ℤ) (hfg : ∀ a w, f (a :: w) = f w + g a w)
    (hg : ∀ a, Adm R 0 (LFs acc stp wt q a (g a)))
    (hup : ∀ a q', stp q a = some q' → q' ≠ q → Adm R 0 (LF acc stp wt q' f)) :
    Adm R 0 (LF acc stp wt q f) := by
  classical
  have hterm : ∀ a, X ^ wt a * LFs acc stp wt q a (fun w => f (a :: w))
      = X ^ wt a * LFs acc stp wt q a f + X ^ wt a * LFs acc stp wt q a (g a) := by
    intro a; rw [← mul_add, ← LFs_add]; simp only [hfg]
  have hrec := LF_eq (acc := acc) (stp := stp) h1 q f
  simp only [hterm, Finset.sum_add_distrib] at hrec
  have hbase : Adm R 0 ((if acc q then C (f []) else 0 : ℤ⟦X⟧)
      + ∑ a, X ^ wt a * LFs acc stp wt q a (g a)) := by
    refine Adm.add ?_ (Adm.sum _ _ fun a _ => (Adm.X_pow _).mul0 (hg a))
    split_ifs
    · exact Adm.C _
    · exact Adm.zero
  have hnon : ∀ a, stp q a ≠ some q → Adm R 0 (X ^ wt a * LFs acc stp wt q a f) := by
    intro a ha
    refine (Adm.X_pow _).mul0 ?_
    rcases hs : stp q a with _ | q'
    · simp only [LFs, hs]; exact Adm.zero
    · simp only [LFs, hs]
      exact hup a q' hs fun h => ha (h ▸ hs)
  by_cases hloop : ∃ a, stp q a = some q
  · obtain ⟨a₀, ha₀⟩ := hloop
    apply Adm.of_loop (h1 a₀) (h2 a₀)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at hrec
    have h0 : LFs acc stp wt q a₀ f = LF acc stp wt q f := by simp only [LFs, ha₀]
    rw [h0] at hrec
    have : (1 - X ^ wt a₀) * LF acc stp wt q f
        = ((if acc q then C (f []) else 0) + ∑ a, X ^ wt a * LFs acc stp wt q a (g a))
          + ∑ a ∈ Finset.univ.erase a₀, X ^ wt a * LFs acc stp wt q a f := by
      linear_combination hrec
    rw [this]
    refine hbase.add (Adm.sum _ _ fun a ha => hnon a fun h => ?_)
    exact (Finset.mem_erase.1 ha).1 (hl a a₀ h ha₀)
  · push Not at hloop
    rw [hrec]
    have := hbase.add (Adm.sum Finset.univ (fun a => X ^ wt a * LFs acc stp wt q a f)
      fun a _ => hnon a (hloop a))
    convert this using 1; ring

/-- If every step that changes the state raises `rank`, and each state has at most one self-loop,
then the moments of order at most `1` in each of two additive statistics `t`, `u` have only
root-of-unity poles. -/
theorem LF_adm [Fintype Λ] {R M : ℕ} (h1 : ∀ a, 1 ≤ wt a) (h2 : ∀ a, wt a ≤ R)
    (rank : Q → ℕ) (hr : ∀ q a q', stp q a = some q' → q' ≠ q → rank q < rank q' ∧ rank q' ≤ M)
    (hl : ∀ q a a', stp q a = some q → stp q a' = some q → a = a') (t u : Λ → ℕ) (q : Q) :
    Adm R 0 (LF acc stp wt q fun _ => 1) ∧
    Adm R 0 (LF acc stp wt q fun w => (total t w : ℤ)) ∧
    Adm R 0 (LF acc stp wt q fun w => (total u w : ℤ)) ∧
    Adm R 0 (LF acc stp wt q fun w => (total t w : ℤ) * total u w) := by
  induction hn : M - rank q using Nat.strong_induction_on generalizing q with
  | _ n ih =>
  have up : ∀ a q', stp q a = some q' → q' ≠ q → _ := fun a q' hs hq =>
    ih (M - rank q') (by have := hr q a q' hs hq; omega) q' rfl
  have succ : ∀ f : List Λ → ℤ, Adm R 0 (LF acc stp wt q f) →
      (∀ a q', stp q a = some q' → q' ≠ q → Adm R 0 (LF acc stp wt q' f)) →
      ∀ a, Adm R 0 (LFs acc stp wt q a f) := by
    intro f h h' a
    rcases hs : stp q a with _ | q'
    · simp only [LFs, hs]; exact Adm.zero
    · simp only [LFs, hs]
      by_cases hq : q' = q
      · rw [hq]; exact h
      · exact h' a q' hs hq
  have cm : ∀ (c : ℤ) (f : List Λ → ℤ), (∀ a, Adm R 0 (LFs acc stp wt q a f)) →
      ∀ a, Adm R 0 (LFs acc stp wt q a fun w => c * f w) := by
    intro c f h a; rw [LFs_const_mul]; exact (Adm.C c).mul0 (h a)
  have h00 : Adm R 0 (LF acc stp wt q fun _ => 1) := by
    refine LF_solve h1 h2 (hl q) (fun _ _ => 0) (fun _ _ => by simp) (fun a => ?_)
      (fun a q' hs hq => (up a q' hs hq).1)
    have := LFs_const_mul (acc := acc) (stp := stp) (wt := wt) q a 0 (fun _ => 1)
    simp only [zero_mul, map_zero] at this
    rw [this]; exact Adm.zero
  have s00 := succ _ h00 fun a q' hs hq => (up a q' hs hq).1
  have h10 : Adm R 0 (LF acc stp wt q fun w => (total t w : ℤ)) :=
    LF_solve h1 h2 (hl q) (fun a _ => (t a : ℤ) * 1)
      (fun a w => by simp only [total, List.map_cons, List.sum_cons]; push_cast; ring)
      (fun a => cm _ _ s00 a) (fun a q' hs hq => (up a q' hs hq).2.1)
  have h01 : Adm R 0 (LF acc stp wt q fun w => (total u w : ℤ)) :=
    LF_solve h1 h2 (hl q) (fun a _ => (u a : ℤ) * 1)
      (fun a w => by simp only [total, List.map_cons, List.sum_cons]; push_cast; ring)
      (fun a => cm _ _ s00 a) (fun a q' hs hq => (up a q' hs hq).2.2.1)
  have s10 := succ _ h10 fun a q' hs hq => (up a q' hs hq).2.1
  have s01 := succ _ h01 fun a q' hs hq => (up a q' hs hq).2.2.1
  refine ⟨h00, h10, h01, ?_⟩
  refine LF_solve h1 h2 (hl q)
    (fun a w => (t a * u a : ℤ) * 1 + ((t a : ℤ) * total u w + (u a : ℤ) * total t w))
    (fun a w => by simp only [total, List.map_cons, List.sum_cons]; push_cast; ring)
    (fun a => ?_) (fun a q' hs hq => (up a q' hs hq).2.2.2)
  rw [LFs_add, LFs_add]
  exact (cm _ _ s00 a).add ((cm _ _ s01 a).add (cm _ _ s10 a))

end Generic

/-! ### The segment automaton -/

variable {R : ℕ}

/-- The letters: nonempty columns. -/
abbrev Col (R : ℕ) := {B : Finset (Fin R) // B.Nonempty}

open Classical in
/-- Phases first, then the number of linked pairs. -/
noncomputable def St.rank (q : St R) : ℕ :=
  (∑ r, q.p r) * (R * R + 1)
    + (Finset.univ.filter fun x : Fin R × Fin R => q.π x.1 x.2).card

theorem card_pairs_le (q : St R) [DecidablePred fun x : Fin R × Fin R => q.π x.1 x.2] :
    (Finset.univ.filter fun x : Fin R × Fin R => q.π x.1 x.2).card ≤ R * R := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp

/-- States met by the automaton: links only join open rows. -/
def St.Good (q : St R) : Prop := ∀ r s, q.π r s → Odd (q.p r) ∧ Odd (q.p s)

theorem St.next_odd (q : St R) (B : Finset (Fin R)) (r : Fin R) :
    Odd ((q.next B).p r) ↔ r ∈ B := by
  classical
  simp only [St.next]
  split_ifs with h
  · exact h.symm
  · by_cases hr : r ∈ B <;> by_cases ho : Odd (q.p r)
    · exact absurd ⟨fun _ => ho, fun _ => hr⟩ h
    · simp only [hr, iff_true]; exact (Nat.not_odd_iff_even.1 ho).add_one
    · simp only [hr, iff_false]; exact Nat.not_odd_iff_even.2 (ho.add_one)
    · exact absurd ⟨fun h => absurd h hr, fun h => absurd h ho⟩ h

theorem St.next_good (q : St R) (B : Finset (Fin R)) : (q.next B).Good := fun r s h =>
  ⟨(q.next_odd B r).2 h.1, (q.next_odd B s).2 h.2.1⟩

theorem St.start_good : (St.start : St R).Good := fun _ _ h => h.elim

/-- A move that changes the state raises the rank. -/
theorem St.rank_lt {q : St R} (hq : q.Good) {B : Finset (Fin R)}
    (hne : q.next B ≠ q) : q.rank < (q.next B).rank := by
  classical
  have hle : ∀ r, q.p r ≤ (q.next B).p r := by
    intro r; simp only [St.next]; split_ifs <;> omega
  have hc := card_pairs_le q
  unfold St.rank
  by_cases hp : ∀ r, (q.next B).p r = q.p r
  · have hB : ∀ r, r ∈ B ↔ Odd (q.p r) := fun r => by rw [← hp r, q.next_odd]
    have hsub : ∀ r s, q.π r s → (q.next B).π r s := fun r s h =>
      ⟨(hB r).2 (hq r s h).1, (hB s).2 (hq r s h).2,
        .single ⟨(hB r).2 (hq r s h).1, (hB s).2 (hq r s h).2, Or.inl h⟩⟩
    have hsum : ∑ r, (q.next B).p r = ∑ r, q.p r := Finset.sum_congr rfl fun r _ => hp r
    rw [hsum]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine ⟨fun x hx => ?_, fun hsup => hne ?_⟩
    · rw [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hsub _ _ hx.2⟩
    · have hπ : (q.next B).π = q.π := by
        funext r s
        refine propext ⟨fun h => ?_, hsub r s⟩
        have := hsup (Finset.mem_filter.2 ⟨Finset.mem_univ (r, s), h⟩)
        exact (Finset.mem_filter.1 this).2
      have hp' : (q.next B).p = q.p := funext hp
      cases hq' : q.next B; cases q
      simp only [hq'] at hπ hp'
      simp_all
  · push Not at hp
    obtain ⟨r, hr⟩ := hp
    have hlt : ∑ r, q.p r < ∑ r, (q.next B).p r :=
      Finset.sum_lt_sum (fun r _ => hle r) ⟨r, Finset.mem_univ r, lt_of_le_of_ne (hle r) hr.symm⟩
    have := Nat.mul_le_mul_right (R * R + 1) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega

theorem St.rank_le {b : Fin R → ℕ} {q : St R} (h : ∀ r, q.p r ≤ 2 * b r) :
    q.rank ≤ (∑ r, 2 * b r) * (R * R + 1) + R * R := by
  classical
  unfold St.rank
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Finset.sum_le_sum fun r _ => h r)) (card_pairs_le q)

/-- The only possible self-loop repeats the open rows. -/
theorem St.loop_unique {q : St R} {B B' : Finset (Fin R)} (h : q.next B = q) (h' : q.next B' = q) :
    B = B' := by
  ext r; rw [← q.next_odd B r, ← q.next_odd B' r, h, h']

/-- The good states, as a type. -/
abbrev GSt (R : ℕ) := {q : St R // q.Good}

open Classical in
noncomputable def gStep (b : Fin R → ℕ) (q : GSt R) (B : Col R) : Option (GSt R) :=
  if q.1.Allowed b B.1 then some ⟨q.1.next B.1, q.1.next_good B.1⟩ else none

theorem glang_iff (b : Fin R → ℕ) (w : List (Col R)) (q : GSt R) :
    Lang (fun q : GSt R => q.1.Accepting b) (gStep b) q w ↔ Accepts b q.1 (w.map Subtype.val) := by
  induction w generalizing q with
  | nil => rfl
  | cons B w ih =>
    simp only [Lang, gStep, List.map_cons, Accepts]
    constructor
    · rintro ⟨q', h, h'⟩
      split_ifs at h with ha
      obtain rfl := Option.some.inj h
      exact ⟨ha, (ih _).1 h'⟩
    · rintro ⟨ha, h⟩
      exact ⟨_, by simp [ha], (ih ⟨_, q.1.next_good B.1⟩).2 h⟩

open Classical in
/-- How many cells a row has in a word of columns. -/
noncomputable def rowLen (r : Fin R) (w : List (Col R)) : ℕ :=
  total (fun B : Col R => if r ∈ B.1 then 1 else 0) w

/-- The number of cells of a word of columns. -/
def size (w : List (Col R)) : ℕ := total (fun B : Col R => B.1.card) w

/-- Segments of shape `b`, as words of nonempty columns. -/
abbrev Seg (b : Fin R → ℕ) := {w : List (Col R) // w ≠ [] ∧ IsSegment b (w.map Subtype.val)}

theorem graded_size : Graded (size : List (Col R) → ℕ) :=
  graded_total fun B => Finset.card_pos.2 B.2

theorem graded_seg (b : Fin R → ℕ) : Graded fun σ : Seg b => size σ.1 :=
  graded_size.comp_injective Subtype.val_injective

/-- **Proposition A (ii).** The segments of shape `b`, counted by cells and weighted by the
lengths of any two rows, each to order at most `1`, have a generating function whose denominator
is a product of factors `1 - x^m` with `m ≤ R`. -/
theorem segment_moments (b : Fin R → ℕ) (hb : ∀ r, 1 ≤ b r) (r s : Fin R) :
    Adm R 0 (GF (fun σ : Seg b => size σ.1) fun _ => 1) ∧
    Adm R 0 (GF (fun σ : Seg b => size σ.1) fun σ => (rowLen r σ.1 : ℤ)) ∧
    Adm R 0 (GF (fun σ : Seg b => size σ.1) fun σ => (rowLen s σ.1 : ℤ)) ∧
    Adm R 0 (GF (fun σ : Seg b => size σ.1) fun σ => (rowLen r σ.1 : ℤ) * rowLen s σ.1) := by
  classical
  have h := LF_adm (acc := fun q : GSt R => q.1.Accepting b) (stp := gStep b)
    (wt := fun B : Col R => B.1.card) (R := R)
    (M := (∑ r, 2 * b r) * (R * R + 1) + R * R)
    (fun B => Finset.card_pos.2 B.2) (fun B => by simpa using Finset.card_le_univ B.1)
    (fun q => q.1.rank)
    (by
      rintro q B q' hs hne
      simp only [gStep] at hs
      split_ifs at hs with ha
      obtain rfl := Option.some.inj hs
      exact ⟨St.rank_lt q.2 fun h => hne (Subtype.ext h), St.rank_le ha.2.1⟩)
    (by
      rintro q B B' h h'
      simp only [gStep] at h h'
      split_ifs at h h'
      have h := congrArg Subtype.val (Option.some.inj h)
      have h' := congrArg Subtype.val (Option.some.inj h')
      exact Subtype.ext (St.loop_unique h h'))
    (fun B => if r ∈ B.1 then 1 else 0) (fun B => if s ∈ B.1 then 1 else 0)
    ⟨St.start, St.start_good⟩
  let e : {w // Lang (fun q : GSt R => q.1.Accepting b) (gStep b) ⟨St.start, St.start_good⟩ w} ≃
      Seg b := Equiv.subtypeEquivRight fun w => by
    rw [glang_iff, accepts_iff hb, ne_eq, ne_eq, List.map_eq_nil_iff]
  have tr : ∀ f : List (Col R) → ℤ,
      LF (fun q : GSt R => q.1.Accepting b) (gStep b) (fun B : Col R => B.1.card)
        ⟨St.start, St.start_good⟩ f = GF (fun σ : Seg b => size σ.1) fun σ => f σ.1 := fun f =>
    GF_equiv (graded_size.comp_injective Subtype.val_injective) e (fun _ => rfl) (fun _ => rfl)
  rw [tr, tr, tr, tr] at h
  exact h

end Gaps
