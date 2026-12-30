import Gaps.Moebius
import Gaps.Value

/-!
# Poles at a root of unity

Let `z` be a primitive `m`-th root of unity. A system `Cs l E` has a pole at `z` only if some cut
stretches `m` bars. For `m = gp l + 1` this singles out the alternating shapes, where exactly one
cut `MF l` does so, and the weighted series reduces to the unweighted one.
-/

namespace Gaps
open PowerSeries

variable {l : List ℕ} {E : Finset (Bar l × Bar l)} {o : Bar l} {z : ℂ} {m : ℕ}

/-- The change of the number of cells of row `i`, and of all cells, under a shift. -/
def dRow (i : Fin l.length) (ρ : Co l → ℤ) : ℤ :=
  ∑ j : Fin (l[i.1]'i.2), (ρ (⟨i, j⟩, true) - ρ (⟨i, j⟩, false))

theorem rowLen_sub (i : Fin l.length) (v ρ : Co l → ℤ) :
    rowLen' i (v - ρ) = rowLen' i v - dRow i ρ := by
  rw [rowLen', rowLen', dRow, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.sub_apply]; ring

theorem size_shift {C : Finset (Co l × Co l × ℤ)} (hC : ∀ B, ((B, false), (B, true), 0) ∈ C)
    {M : Finset (Co l)} {q : Co l} (hu : Up C M) (v : Co l → ℤ) :
    sizeC (v + sh q M) = sizeC v + (str M).card := by
  have e : ((str M).card : ℤ) = ∑ B : Bar l, (sh q M (B, true) - sh q M (B, false)) := by
    rw [str, Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun B _ => ?_
    have := hu _ (hC B)
    simp only at this
    unfold sh
    by_cases h1 : (B, false) ∈ M
    · simp [h1, this h1]
    · by_cases h2 : (B, true) ∈ M <;> simp [h1, h2]
  rw [e, sizeC, sizeC, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun B _ => by simp only [Pi.add_apply]; ring

theorem lk_connected (hc : ConnB E) : Connected (Lnk (Cs l E)) Set.univ := by
  have bar : ∀ (B : Bar l) (a b : Bool), Conn (Lnk (Cs l E)) Set.univ (B, a) (B, b) := by
    intro B a b
    have h : Lnk (Cs l E) (B, false) (B, true) := ⟨0, Or.inl (mem_base_le B)⟩
    cases a <;> cases b
    · exact Conn.refl
    · exact Conn.single trivial trivial h
    · exact Conn.single trivial trivial h.symm
    · exact Conn.refl
  have step : ∀ B B' : Bar l, (B, B') ∈ E → Lnk (Cs l E) (B, false) (B', true) := fun B B' h =>
    ⟨0, Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, by simp [tcons]⟩))⟩
  have key : ∀ B B', Conn (bg E) Set.univ B B' → ∀ a b,
      Conn (Lnk (Cs l E)) Set.univ (B, a) (B', b) := by
    intro B B' h
    induction h with
    | refl => exact bar B
    | @tail D D' _ h ih =>
      intro a b
      rcases h.2.2 with h | h
      · exact ((ih a false).trans (Conn.single trivial trivial (step _ _ h))).trans (bar _ _ _)
      · exact ((ih a true).trans (Conn.single trivial trivial (step _ _ h).symm)).trans (bar _ _ _)
  rintro ⟨B, a⟩ _ ⟨B', b⟩ _
  exact key B B' (hc B trivial B' trivial) a b

/-- Every cut stretches a bar. -/
theorem str_pos (hc : ConnB E) {M : Finset (Co l)} (hM : Cut (Cs l E) M) (hu : Up (Cs l E) M) :
    1 ≤ (str M).card := by
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
  intro h0
  have hd : ∀ B : Bar l, (B, true) ∈ M → (B, false) ∈ M := fun B h => by
    by_contra h'
    have : B ∈ str M := Finset.mem_filter.2 ⟨Finset.mem_univ _, h', h⟩
    rw [h0] at this; simp at this
  obtain ⟨⟨B, a⟩, hx⟩ := hM.1; obtain ⟨⟨B', b⟩, hy⟩ := hM.2.1
  have hB : (B, false) ∈ M := by cases a; exacts [hx, hd B hx]
  have hB' : (B', false) ∉ M := fun h => hy (by cases b; exacts [h, hu _ (mem_base_le B') h])
  obtain ⟨D, _, hD, D', _, hD', h⟩ := exists_crossing (P := {B | (B, false) ∈ M}) hc
    (x := B) (y := B') trivial hB trivial hB'
  have hD : (D, false) ∈ M := hD
  have hD' : (D', false) ∉ M := hD'
  rcases h with h | h
  · have h1 := hu ((D, false), (D', true), 0) (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨_, h, by simp [tcons]⟩)) hD
    exact hD' (hd _ h1)
  · have h1 := hu ((D, false), (D', true), 0) (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨_, h, by simp [tcons]⟩)) hD
    exact hD' (hd _ h1)

/-- **Regularity.** A tame function has no pole at `z` if it vanishes at all cuts that stretch a
multiple of `m` bars. -/
theorem rg_of_tame (hz : IsPrimitiveRoot z m) (hE : E ⊆ pairs l) (hpos : ∀ a ∈ l, 1 ≤ a)
    (hc : ConnB E) (hm : gp l + 1 ≤ m) {φ : (Co l → ℤ) → ℤ} (ht : Tame (Cs l E) (o, false) φ)
    (hs : Sup sizeC φ) (h0 : ∀ v, φ v ≠ 0 → v (o, false) = 0)
    (hv : ∃ G : ℕ, ∀ M, Cut (Cs l E) M → Up (Cs l E) M → (str M).card = m →
      ∀ v, Sep (Cs l E) G M v → φ v = 0) : Rg z (Sr sizeC φ) := by
  classical
  obtain ⟨G, hv⟩ := hv
  let X' : Finset (Finset (Co l)) := Finset.univ.filter fun M =>
    Cut (Cs l E) M ∧ Up (Cs l E) M ∧ (str M).card = m
  refine Rg.of_prod (rays (Cs l E) X') (d := fun M => (str M).card) (fun M hM => ?_)
    (tame_rational (lk_connected hc) ht hs h0 (fun M hM v => ?_) ⟨G, fun M hM => ?_⟩)
  · obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 hM
    have hle := stretched_le hE hpos h1 h2
    have hne : (str M).card ≠ m := fun h => h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h⟩)
    have := str_pos hc h1 h2
    exact fun h => absurd (Nat.le_of_dvd (by omega) ((hz.pow_eq_one_iff_dvd _).1 h)) (by omega)
  · obtain ⟨_, _, h2, _⟩ := Finset.mem_filter.1 hM
    exact size_shift mem_base_le h2 v
  · obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.1 hM
    exact hv M h1 h2 h3

/-! ### Weights -/

/-- Third differences of the weight vanish. -/
def Quad (g : (Co l → ℤ) → ℤ) : Prop := ∀ ρ v, D3 ρ g v = 0

theorem quad_one : Quad (l := l) fun _ => 1 := fun ρ v => by rw [D3_apply]; ring
theorem quad_row (i : Fin l.length) : Quad (rowLen' i) := fun ρ v => by
  rw [D3_apply]; simp only [rowLen_sub]; ring
theorem quad_mul (i j : Fin l.length) : Quad fun v => rowLen' i v * rowLen' j v := fun ρ v => by
  rw [D3_apply]; simp only [rowLen_sub]; ring

theorem ind_o {C : Finset (Co l × Co l × ℤ)} {q : Co l} {g : (Co l → ℤ) → ℤ} (v : Co l → ℤ)
    (h : ind C q g v ≠ 0) : v q = 0 := by
  classical
  by_contra h'; exact h (ite_eq_right fun a => h' a.1)

section
variable (hne : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) (ho : IsO o)
include hne hpos ho

/-- No pole at a root of unity of order larger than `gp l + 1`, and none at order `gp l + 1`
unless the shape alternates and `E` contains the outer contacts. -/
theorem ind_rg (hz : IsPrimitiveRoot z m) (hE : E ⊆ pairs l) (hc : ConnB E)
    (h : gp l + 1 < m ∨ gp l + 1 = m ∧ NC l ∧ ¬ (Alt l ∧
      ∀ p ∈ pairs l, (p.1.1.1 % 2 = 0 → IsFst p.2 ∨ IsLst p.2) →
        (p.1.1.1 % 2 = 1 → IsFst p.1 ∨ IsLst p.1) → p ∈ E))
    {g : (Co l → ℤ) → ℤ} (hg : Quad g) : Rg z (Sr sizeC (ind (Cs l E) (o, false) g)) := by
  refine rg_of_tame hz hE hpos hc (by omega) (tame_ind hg) (sup_ind hne hpos ho hE hc g) ind_o
    ⟨0, fun M h1 h2 h3 => ?_⟩
  exfalso
  rcases h with h | ⟨h, hn, h'⟩
  · have := stretched_le hE hpos h1 h2; omega
  · obtain ⟨a, _, b⟩ := stretched_eq hE hpos hn h1 h2 (by omega)
    exact h' ⟨a, b⟩

omit hne hpos ho in
/-- Away from the constraints that `M` stretches, moving `M` stays inside the solutions. -/
theorem sol_near {ι : Type*} [DecidableEq ι] {C : Finset (ι × ι × ℤ)} {q : ι} {B : ℕ}
    (hB : ∀ c ∈ C, |c.2.2| ≤ B) {M : Finset ι} (hu : Up C M) {v : ι → ℤ} (hs : Sep C (B + 2) M v) :
    Sol C q (v - sh q M) ↔ Sol C q v := by
  refine and_congr (by rw [Pi.sub_apply, sh_o, sub_zero]) (forall₂_congr fun c hc => ?_)
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases e : c.1 ∈ M ↔ c.2.1 ∈ M
  · have := sh_sub_same (o := q) e; omega
  · have h1 : c.1 ∉ M := fun h => e ⟨fun _ => hu c hc h, fun _ => h⟩
    have h2 : c.2.1 ∈ M := by by_contra h; exact e ⟨fun h' => absurd h' h1, fun h' => absurd h' h⟩
    have := hs _ h2 _ h1 (lk_of_mem hc).symm
    have a1 := abs_le.1 (sh_le (o := q) M c.1); have a2 := abs_le.1 (sh_le (o := q) M c.2.1)
    have a3 := abs_le.1 (hB c hc)
    push_cast at this; omega

end

/-- The cut of an alternating shape that stretches all single bars and all middle bars. -/
def MF (l : List ℕ) [DecidablePred (Mst (l := l))] : Finset (Co l) := Finset.univ.filter Mst

section Alt
variable [DecidablePred (Mst (l := l))]
variable (hne : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) (ho : IsO o) (hn : NC l)
  (hz : IsPrimitiveRoot z m) (hE : E ⊆ pairs l) (hc : ConnB E) (hm : gp l + 1 = m)
include hne hpos ho hn hz hE hc hm

omit hne ho hz hc in
theorem eq_MF {M : Finset (Co l)} (h1 : Cut (Cs l E) M) (h2 : Up (Cs l E) M)
    (h3 : (str M).card = m) : M = MF l := by
  ext x
  rw [(stretched_eq hE hpos hn h1 h2 (by omega)).2.1 x]; simp [MF]

omit hne ho in
/-- Functions that vanish where the cut `MF l` is far open have no pole. -/
theorem rg_of_vanish {φ : (Co l → ℤ) → ℤ} (ht : Tame (Cs l E) (o, false) φ)
    (hs : Sup sizeC φ) (h0 : ∀ v, φ v ≠ 0 → v (o, false) = 0)
    (hv : ∃ G : ℕ, Up (Cs l E) (MF l) → ∀ v, Sep (Cs l E) G (MF l) v → φ v = 0) :
    Rg z (Sr sizeC φ) := by
  obtain ⟨G, hv⟩ := hv
  refine rg_of_tame hz hE hpos hc hm.le ht hs h0 ⟨G, fun M h1 h2 h3 => ?_⟩
  obtain rfl := eq_MF hpos hn hE hm h1 h2 h3
  exact hv h2

/-- The second difference along the cut, for a weight whose second difference is the constant `a`,
is `a` times the unweighted indicator, up to a function without pole. -/
theorem second_diff (hu : Up (Cs l E) (MF l)) (hstr : (str (MF l)).card = m)
    {g : (Co l → ℤ) → ℤ} (hg : Quad g) {a : ℤ}
    (ha : ∀ v, Dl (sh (o, false) (MF l)) (Dl (sh (o, false) (MF l)) g) v = a) :
    Rg z ((1 - X ^ m) ^ 2 * Sr sizeC (ind (Cs l E) (o, false) g)
      - C a * Sr sizeC (ind (Cs l E) (o, false) fun _ => 1)) := by
  classical
  set ρ := sh (o, false) (MF l) with hρ
  have hd : ∀ v, sizeC (v + ρ) = sizeC v + m := fun v => by
    rw [hρ, size_shift mem_base_le hu v, hstr]
  have s1 := sup_ind hne hpos ho hE hc g
  have s2 := sup_ind hne hpos ho hE hc fun _ => 1
  have s3 : Sup sizeC fun v => a * ind (Cs l E) (o, false) (fun _ => 1) v :=
    s2.of_imp fun v hv => right_ne_zero_of_mul hv
  have e : (1 - X ^ m) ^ 2 * Sr sizeC (ind (Cs l E) (o, false) g)
      - C a * Sr sizeC (ind (Cs l E) (o, false) fun _ => 1)
      = Sr sizeC fun v => Dl ρ (Dl ρ (ind (Cs l E) (o, false) g)) v
          - a * ind (Cs l E) (o, false) (fun _ => 1) v := by
    rw [Sr_sub ((s1.Dl hd).Dl hd) s3, Sr_Dl (s1.Dl hd) hd, Sr_Dl s1 hd, Sr_mul _ s2]; ring
  rw [e]
  have hle : ∀ u, |ρ u| ≤ 1 := sh_le _
  refine rg_of_vanish hpos hn hz hE hc hm
    ((((tame_ind hg).Dl hle).Dl hle).sub ((tame_ind quad_one).mul a))
    (((s1.Dl hd).Dl hd).sub s3) (fun v hv => ?_) ?_
  · by_contra h
    have hz' : ∀ (g' : (Co l → ℤ) → ℤ) (w : Co l → ℤ), w (o, false) = v (o, false) →
        ind (Cs l E) (o, false) g' w = 0 := fun g' w hw => by
      by_contra h'; exact h (hw ▸ ind_o w h')
    have hρo : ∀ w : Co l → ℤ, (w - ρ) (o, false) = w (o, false) := fun w => by
      rw [Pi.sub_apply, hρ, sh_o, sub_zero]
    apply hv
    simp only [Dl]
    rw [hz' _ v rfl, hz' _ _ (hρo v), hz' _ _ ((hρo _).trans (hρo v)), hz' _ v rfl]; ring
  · obtain ⟨B, hB⟩ := exists_bound (Cs l E)
    refine ⟨B + 2 + 2 * 1, fun _ v hs => ?_⟩
    have n1 := sol_near (q := (o, false)) hB hu (hs.mono (by omega))
    have n2 := sol_near (q := (o, false)) (v := v - ρ) hB hu
      (hs.near fun u => by
        have := abs_le.1 (hle u); rw [Pi.sub_apply, abs_le]; push_cast; omega)
    rw [← hρ] at n1 n2
    have hav := ha v
    simp only [Dl, ind] at hav ⊢
    by_cases h : Sol (Cs l E) (o, false) v
    · have h1 := n1.2 h
      have h2 := n2.2 h1
      simp only [ite_eq_left h, ite_eq_left h1, ite_eq_left h2]
      linarith
    · have h1 := fun a => h (n1.1 a)
      have h2 := fun a => h1 (n2.1 a)
      simp only [ite_eq_right h, ite_eq_right h1, ite_eq_right h2]
      ring

end Alt
end Gaps
