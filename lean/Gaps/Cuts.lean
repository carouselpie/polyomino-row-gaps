import Gaps.Support
import Gaps.Rows

/-!
# Cuts of a system of difference constraints

`C` is a finite set of constraints `v x + d ≤ v y`, stored as `(x, y, d)`. Two coordinates are
linked if a constraint compares them. When a point has a large gap, some set `M` can be moved such
that `M` and its complement are both connected through links, and every link between them crosses
the gap (`leaf_cut`). This gives the denominators of the series (`tame_rational`).
-/

namespace Gaps
open PowerSeries

variable {ι : Type*}

/-- Two coordinates are compared by a constraint. -/
def Lnk (C : Finset (ι × ι × ℤ)) (x y : ι) : Prop := ∃ d, (x, y, d) ∈ C ∨ (y, x, d) ∈ C

theorem Lnk.symm {C : Finset (ι × ι × ℤ)} {x y : ι} (h : Lnk C x y) : Lnk C y x := by
  obtain ⟨d, h⟩ := h; exact ⟨d, h.symm⟩

/-- Links between `M` and its complement go up by more than `G`. -/
def Sep (C : Finset (ι × ι × ℤ)) (G : ℕ) (M : Finset ι) (v : ι → ℤ) : Prop :=
  ∀ x ∈ M, ∀ y ∉ M, Lnk C x y → v y + G < v x

/-- Constraints point into `M`, never out of it. -/
def Up (C : Finset (ι × ι × ℤ)) (M : Finset ι) : Prop := ∀ c ∈ C, c.1 ∈ M → c.2.1 ∈ M

/-- A proper nonempty set such that it and its complement are connected. -/
def Cut (C : Finset (ι × ι × ℤ)) (M : Finset ι) : Prop :=
  M.Nonempty ∧ (∃ x, x ∉ M) ∧ Connected (Lnk C) {x | x ∈ M} ∧ Connected (Lnk C) {x | x ∉ M}

section Graph
variable {A : ι → ι → Prop}

/-- A two-coloured connected graph has a one-coloured connected piece with connected complement,
such that all edges leaving the piece change the colour. -/
theorem exists_leaf [Finite ι] (hA : ∀ x y, A x y → A y x) (hc : Connected A Set.univ)
    {Q : ι → Prop} (h1 : ∃ x, Q x) (h2 : ∃ x, ¬ Q x) :
    ∃ Y : Set ι, Y.Nonempty ∧ (∃ x, x ∉ Y) ∧ Connected A Y ∧ Connected A Yᶜ ∧
      ((∀ x ∈ Y, Q x) ∨ ∀ x ∈ Y, ¬ Q x) ∧ ∀ x ∈ Y, ∀ y ∉ Y, A x y → (Q x ↔ ¬ Q y) := by
  classical
  let H : SimpleGraph ι :=
    { Adj := fun x y => x ≠ y ∧ A x y ∧ (Q x ↔ Q y)
      symm := ⟨fun x y h => ⟨h.1.symm, hA _ _ h.2.1, h.2.2.symm⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  let cc := H.connectedComponentMk
  have inside : ∀ x y, cc x = cc y → Conn A {z | cc z = cc x} x y ∧ (Q x ↔ Q y) := by
    intro x y h
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (SimpleGraph.ConnectedComponent.exact h)
    clear * - h
    induction h with
    | refl => exact ⟨Conn.refl, Iff.rfl⟩
    | @tail b c hb hbc ih =>
      have e1 : cc b = cc x := (SimpleGraph.ConnectedComponent.sound
        ((SimpleGraph.reachable_iff_reflTransGen _ _).2 hb)).symm
      have e2 : cc c = cc x := by
        rw [← e1]; exact (SimpleGraph.ConnectedComponent.sound hbc.reachable).symm
      exact ⟨Relation.ReflTransGen.tail ih.1 ⟨e1, e2, hbc.2.1⟩, ih.2.trans hbc.2.2⟩
  let K : SimpleGraph H.ConnectedComponent :=
    { Adj := fun c d => c ≠ d ∧ ∃ x y, cc x = c ∧ cc y = d ∧ A x y
      symm := ⟨fun c d ⟨h, x, y, a, b, e⟩ => ⟨h.symm, y, x, b, a, hA _ _ e⟩⟩
      loopless := ⟨fun c h => h.1 rfl⟩ }
  obtain ⟨x1, hx1⟩ := h1
  obtain ⟨x2, hx2⟩ := h2
  have hK : K.Connected := by
    have : Nonempty H.ConnectedComponent := ⟨cc x1⟩
    refine ⟨fun c d => ?_⟩
    induction c using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
    induction d using SimpleGraph.ConnectedComponent.ind with | _ y => ?_
    have h := hc x trivial y trivial
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hbc ih =>
      refine ih.trans ?_
      by_cases e : cc b = cc c
      · change K.Reachable (cc b) (cc c); rw [e]
      · exact SimpleGraph.Adj.reachable ⟨e, b, c, rfl, rfl, hbc.2.2⟩
  have : Nontrivial H.ConnectedComponent :=
    ⟨⟨cc x1, cc x2, fun h => hx2 ((inside _ _ h).2.1 hx1)⟩⟩
  obtain ⟨c, hcc⟩ := hK.exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨x0, hx0⟩ : ∃ x, cc x = c := c.exists_rep
  refine ⟨{x | cc x = c}, ⟨x0, hx0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    exact hx2 ((inside x1 x2 ((h x1).trans (h x2).symm)).2.1 hx1)
  · intro x hx y hy
    have hx : cc x = c := hx
    have := (inside x y (hx.trans (Eq.symm hy))).1
    rwa [hx] at this
  · intro x hx y hy
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1
      (hcc.preconnected ⟨cc x, hx⟩ ⟨cc y, hy⟩)
    have : ∀ d : ({c}ᶜ : Set H.ConnectedComponent),
        Relation.ReflTransGen (K.induce {c}ᶜ).Adj ⟨cc x, hx⟩ d →
        ∀ z, cc z = d.1 → Conn A {x | cc x = c}ᶜ x z := by
      intro d hd
      induction hd with
      | refl =>
        intro z hz
        refine (inside x z hz.symm).1.mono fun t ht => ?_
        have ht : cc t = cc x := ht
        have hx : cc x ≠ c := hx
        intro h; exact hx (ht ▸ h)
      | @tail d e _ hde ih =>
        intro z hz
        obtain ⟨_, p, q, hp, hq, hpq⟩ : K.Adj d.1 e.1 := hde
        have hd : cc p ∈ ({c}ᶜ : Set _) := hp ▸ d.2
        have he : cc q ∈ ({c}ᶜ : Set _) := hq ▸ e.2
        refine ((ih p hp).trans (Conn.single hd he hpq)).trans
          ((inside q z (hq.trans hz.symm)).1.mono fun t ht => ?_)
        have ht : cc t = cc q := ht
        intro h; exact he (ht ▸ h)
    exact this _ hr y rfl
  · by_cases h : Q x0
    · exact Or.inl fun x hx => (inside x0 x (hx0.trans (Eq.symm hx))).2.1 h
    · exact Or.inr fun x hx hq => h ((inside x0 x (hx0.trans (Eq.symm hx))).2.2 hq)
  · intro x hx y hy hxy
    have hne : ¬ (Q x ↔ Q y) := fun h => hy (by
      by_cases e : x = y
      · exact e ▸ hx
      · exact (SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (G := H) ⟨fun h => e h.symm, hA _ _ hxy, h.symm⟩)).trans hx)
    tauto
end Graph

variable [DecidableEq ι] {C : Finset (ι × ι × ℤ)} {o : ι}

omit [DecidableEq ι] in
theorem leaf_cut [Fintype ι] (hc : Connected (Lnk C) Set.univ) {G : ℕ} {a : ℤ} {v : ι → ℤ} (h : GapAt G a v) :
    ∃ M, Cut C M ∧ Sep C G M v := by
  classical
  obtain ⟨h0, ⟨x1, h1⟩, x2, h2⟩ := h
  obtain ⟨Y, a1, a2, a3, a4, a5, a6⟩ := exists_leaf (A := Lnk C) (fun _ _ h => h.symm) hc
    (Q := fun x => v x ≤ a) ⟨x1, h1⟩ ⟨x2, by omega⟩
  rcases a5 with a5 | a5
  · refine ⟨Finset.univ.filter (· ∉ Y), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := a2; exact ⟨x, by simpa using hx⟩
    · obtain ⟨x, hx⟩ := a1; exact ⟨x, by simpa using hx⟩
    · convert a4 using 1; ext; simp
    · convert a3 using 1; ext; simp
    · intro x hx y hy hl
      have hx : x ∉ Y := by simpa using hx
      have hy : y ∈ Y := by simpa using hy
      have h1 : v y ≤ a := a5 y hy; have h2 : ¬ v x ≤ a := (a6 y hy x hx hl.symm).1 h1
      have := h0 x; omega
  · refine ⟨Finset.univ.filter (· ∈ Y), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨x, hx⟩ := a1; exact ⟨x, by simpa using hx⟩
    · obtain ⟨x, hx⟩ := a2; exact ⟨x, by simpa using hx⟩
    · convert a3 using 1; ext; simp
    · convert a4 using 1; ext; simp
    · intro x hx y hy hl
      have hx : x ∈ Y := by simpa using hx
      have hy : y ∉ Y := by simpa using hy
      have h1 : ¬ v x ≤ a := a5 x hx
      have h2 : v y ≤ a := by by_contra h; exact h1 ((a6 x hx y hy hl).2 h)
      have := h0 x; omega

/-! ### Rays -/

/-- Move `M` up by one, keeping the coordinate `o` in place. -/
def sh (o : ι) (M : Finset ι) : ι → ℤ :=
  fun u => (if u ∈ M then 1 else 0) - if o ∈ M then 1 else 0

theorem sh_o (M : Finset ι) : sh o M o = 0 := by simp [sh]
theorem sh_le (M : Finset ι) (u : ι) : |sh o M u| ≤ 1 := by
  unfold sh; split_ifs <;> simp

theorem sh_sub_same {M : Finset ι} {x y : ι} (h : x ∈ M ↔ y ∈ M) : sh o M y - sh o M x = 0 := by
  unfold sh; by_cases hx : x ∈ M
  · simp [hx, h.1 hx]
  · have hy : y ∉ M := fun h' => hx (h.2 h')
    simp [hx, hy]

/-- The functions the argument applies to: at a point where the links of `M` are stretched, moving
`M` is invisible to third differences, and the function vanishes if a constraint points out of `M`. -/
def Tame (C : Finset (ι × ι × ℤ)) (o : ι) (φ : (ι → ℤ) → ℤ) : Prop :=
  ∃ G : ℕ, ∀ M v, Sep C G M v → (Up C M → D3 (sh o M) φ v = 0) ∧ (¬ Up C M → φ v = 0)

omit [DecidableEq ι] in
theorem Sep.mono {G G' : ℕ} (h : G ≤ G') {M : Finset ι} {v : ι → ℤ} (hs : Sep C G' M v) :
    Sep C G M v := fun x hx y hy hl => by have := hs x hx y hy hl; omega

omit [DecidableEq ι] in
theorem Sep.near {G N : ℕ} {M : Finset ι} {v w : ι → ℤ} (hs : Sep C (G + 2 * N) M v)
    (h : ∀ u, |w u - v u| ≤ N) : Sep C G M w := fun x hx y hy hl => by
  have := hs x hx y hy hl; have h1 := abs_le.1 (h x); have h2 := abs_le.1 (h y)
  push_cast at this; omega

variable {φ ψ : (ι → ℤ) → ℤ}

theorem Tame.sub (h : Tame C o φ) (h' : Tame C o ψ) : Tame C o (fun v => φ v - ψ v) := by
  obtain ⟨G, h⟩ := h; obtain ⟨G', h'⟩ := h'
  refine ⟨max G G', fun M v hs => ?_⟩
  have a := h M v (hs.mono (le_max_left _ _)); have b := h' M v (hs.mono (le_max_right _ _))
  refine ⟨fun hu => ?_, fun hu => by
    change φ v - ψ v = 0; rw [a.2 hu, b.2 hu]; rfl⟩
  have a := a.1 hu; have b := b.1 hu
  rw [D3_apply] at a b ⊢; linarith

theorem Tame.mul (c : ℤ) (h : Tame C o φ) : Tame C o (fun v => c * φ v) := by
  obtain ⟨G, h⟩ := h
  refine ⟨G, fun M v hs => ⟨fun hu => ?_, fun hu => by
    change c * φ v = 0; rw [(h M v hs).2 hu, mul_zero]⟩⟩
  have a := (h M v hs).1 hu
  rw [D3_apply] at a ⊢; linear_combination c * a

theorem Tame.shift (h : Tame C o φ) {σ : ι → ℤ} (hσ : ∀ u, |σ u| ≤ 1) :
    Tame C o (fun v => φ (v - σ)) := by
  obtain ⟨G, h⟩ := h
  refine ⟨G + 2 * 1, fun M v hs => ?_⟩
  have := h M (v - σ) (hs.near fun u => by
    have := hσ u; rw [Pi.sub_apply]; rw [abs_le] at this ⊢; push_cast; omega)
  refine ⟨fun hu => ?_, this.2⟩
  have a := this.1 hu
  rw [D3_apply] at a ⊢
  simpa only [sub_right_comm _ (sh o M) σ] using a

theorem Tame.Dl (h : Tame C o φ) {σ : ι → ℤ} (hσ : ∀ u, |σ u| ≤ 1) : Tame C o (Dl σ φ) :=
  h.sub (h.shift hσ)

open Classical in
/-- Restrict a function to the points where some constraint of `C'` is not stretched much. -/
noncomputable def small (C' : Finset (ι × ι × ℤ)) (K : ℕ) (φ : (ι → ℤ) → ℤ) : (ι → ℤ) → ℤ :=
  fun v => if ∃ c ∈ C', v c.2.1 < v c.1 + K then φ v else 0

omit [DecidableEq ι] in
theorem lk_of_mem {c : ι × ι × ℤ} (h : c ∈ C) : Lnk C c.1 c.2.1 := ⟨c.2.2, Or.inl h⟩

/-- Moving `M` once more does not change which constraints are stretched. -/
theorem Tame.small {C' : Finset (ι × ι × ℤ)} (hC : C' ⊆ C) (K : ℕ) (h : Tame C o φ) :
    Tame C o (small C' K φ) := by
  classical
  obtain ⟨G, h⟩ := h
  refine ⟨G + (K + 6), fun M v hs => ?_⟩
  have hs' := hs.mono (show G ≤ G + (K + 6) by omega)
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · have key : ∀ w : ι → ℤ, (∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ ∀ u, w u = v u - j * sh o M u) →
        ((∃ c ∈ C', w c.2.1 < w c.1 + K) ↔ ∃ c ∈ C', v c.2.1 < v c.1 + K) := by
      rintro w ⟨j, j0, j3, hj⟩
      refine exists_congr fun c => and_congr_right fun hc => ?_
      rw [hj, hj]
      by_cases e : c.1 ∈ M ↔ c.2.1 ∈ M
      · have := sh_sub_same (o := o) e
        have : sh o M c.2.1 = sh o M c.1 := by omega
        rw [this]; omega
      · have h1 : c.1 ∉ M := fun h => e ⟨fun _ => hu c (hC hc) h, fun _ => h⟩
        have h2 : c.2.1 ∈ M := by by_contra h; exact e ⟨fun h' => absurd h' h1, fun h' => absurd h' h⟩
        have := hs _ h2 _ h1 (lk_of_mem (hC hc)).symm
        have a1 := abs_le.1 (sh_le (o := o) M c.1); have a2 := abs_le.1 (sh_le (o := o) M c.2.1)
        push_cast at this
        clear hj; interval_cases j <;> omega
    have a := (h M v hs').1 hu
    rw [D3_apply] at a ⊢
    unfold Gaps.small
    rw [if_congr (key (v - sh o M) ⟨1, by norm_num, by norm_num, fun u => by simp⟩) rfl rfl,
      if_congr (key (v - sh o M - sh o M) ⟨2, by norm_num, by norm_num, fun u => by
        simp only [Pi.sub_apply]; ring⟩) rfl rfl,
      if_congr (key (v - sh o M - sh o M - sh o M) ⟨3, by norm_num, by norm_num, fun u => by
        simp only [Pi.sub_apply]; ring⟩) rfl rfl]
    split_ifs
    · exact a
    · ring
  · unfold Gaps.small; rw [(h M v hs').2 hu, ite_self]

/-! ### The indicator of a system of constraints -/

/-- The points that satisfy all constraints and are `0` at `o`. -/
def Sol (C : Finset (ι × ι × ℤ)) (o : ι) (v : ι → ℤ) : Prop :=
  v o = 0 ∧ ∀ c ∈ C, v c.1 + c.2.2 ≤ v c.2.1

open Classical in
/-- `w` on the solutions, `0` elsewhere. -/
noncomputable def ind (C : Finset (ι × ι × ℤ)) (o : ι) (w : (ι → ℤ) → ℤ) : (ι → ℤ) → ℤ :=
  fun v => if Sol C o v then w v else 0

omit [DecidableEq ι] in
theorem exists_bound (C : Finset (ι × ι × ℤ)) : ∃ B : ℕ, ∀ c ∈ C, |c.2.2| ≤ B :=
  ⟨∑ c ∈ C, c.2.2.natAbs, fun c hc => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun c : ι × ι × ℤ => c.2.2.natAbs)
      (fun _ _ => Nat.zero_le _) hc⟩

theorem tame_ind {w : (ι → ℤ) → ℤ} (hw : ∀ ρ v, D3 ρ w v = 0) : Tame C o (ind C o w) := by
  classical
  obtain ⟨B, hB⟩ := exists_bound C
  refine ⟨B + 6, fun M v hs => ⟨fun hu => ?_, fun hu => ?_⟩⟩
  · have key : ∀ z : ι → ℤ, (∃ j : ℤ, 0 ≤ j ∧ j ≤ 3 ∧ ∀ u, z u = v u - j * sh o M u) →
        (Sol C o z ↔ Sol C o v) := by
      rintro z ⟨j, j0, j3, hj⟩
      refine and_congr (by rw [hj, sh_o]; simp) (forall₂_congr fun c hc => ?_)
      rw [hj, hj]
      by_cases e : c.1 ∈ M ↔ c.2.1 ∈ M
      · have := sh_sub_same (o := o) e
        have : sh o M c.2.1 = sh o M c.1 := by omega
        rw [this]; omega
      · have h1 : c.1 ∉ M := fun h => e ⟨fun _ => hu c hc h, fun _ => h⟩
        have h2 : c.2.1 ∈ M := by by_contra h; exact e ⟨fun h' => absurd h' h1, fun h' => absurd h' h⟩
        have := hs _ h2 _ h1 (lk_of_mem hc).symm
        have a1 := abs_le.1 (sh_le (o := o) M c.1); have a2 := abs_le.1 (sh_le (o := o) M c.2.1)
        have a3 := abs_le.1 (hB c hc)
        push_cast at this
        clear hj; interval_cases j <;> omega
    have a := hw (sh o M) v
    rw [D3_apply] at a ⊢
    unfold ind
    rw [if_congr (key (v - sh o M) ⟨1, by norm_num, by norm_num, fun u => by simp⟩) rfl rfl,
      if_congr (key (v - sh o M - sh o M) ⟨2, by norm_num, by norm_num, fun u => by
        simp only [Pi.sub_apply]; ring⟩) rfl rfl,
      if_congr (key (v - sh o M - sh o M - sh o M) ⟨3, by norm_num, by norm_num, fun u => by
        simp only [Pi.sub_apply]; ring⟩) rfl rfl]
    split_ifs
    · exact a
    · ring
  · unfold ind Up at *
    push Not at hu
    obtain ⟨c, hc, h1, h2⟩ := hu
    refine ite_eq_right fun h => ?_
    have := h.2 c hc; have := hs _ h1 _ h2 (lk_of_mem hc); have a3 := abs_le.1 (hB c hc)
    push_cast at *; omega

/-! ### Rationality -/

open Classical in
/-- The cuts that contribute a factor: `Cut`, upward closed, and not in the exceptional set. -/
noncomputable def rays [Fintype ι] (C : Finset (ι × ι × ℤ)) (E : Finset (Finset ι)) : Finset (Finset ι) :=
  Finset.univ.filter fun M => Cut C M ∧ Up C M ∧ M ∉ E

/-- **Rationality.** The series of a tame function has denominator `Π (1 - x^(f M))^3`, over the
cuts `M` at which the function does not vanish. -/
theorem tame_rational [Fintype ι] {s : (ι → ℤ) → ℤ} (hc : Connected (Lnk C) Set.univ) (ht : Tame C o φ)
    (hs : Sup s φ) (ho : ∀ v, φ v ≠ 0 → v o = 0) {f : Finset ι → ℕ} {E : Finset (Finset ι)}
    (hf : ∀ M ∈ rays C E, ∀ v, s (v + sh o M) = s v + f M)
    (hE : ∃ G : ℕ, ∀ M ∈ E, ∀ v, Sep C G M v → φ v = 0) :
    ∃ P : Polynomial ℤ, (∏ M ∈ rays C E, (1 - X ^ f M : ℤ⟦X⟧) ^ 3) * Sr s φ = P := by
  classical
  obtain ⟨G, ht⟩ := ht; obtain ⟨G', hE⟩ := hE
  let L := (rays C E).toList.map (sh o)
  have hd : ∀ M ∈ rays C E, (s (sh o M) - s 0).toNat = f M := fun M hM => by
    have := hf M hM 0; rw [zero_add] at this; omega
  have := Sr_rational (s := s) (φ := φ) (L := L) (o := o) (d := fun ρ => (s ρ - s 0).toNat)
    (G := max G G' + 2 * (3 * L.length)) ?_ ?_ ?_ hs ho ?_
  · obtain ⟨P, hP⟩ := this
    refine ⟨P, ?_⟩
    rw [← hP, List.map_map, ← Finset.prod_map_toList]
    congr 2
    exact List.map_congr_left fun M hM => by
      simp only [Function.comp, hd M (Finset.mem_toList.1 hM)]
  · intro ρ hρ v
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hρ
    have hM := Finset.mem_toList.1 hM
    rw [hf M hM, hd M hM]
  · intro ρ hρ u
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hρ; exact sh_le M u
  · intro ρ hρ
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hρ; exact sh_o M
  · intro v a hg
    obtain ⟨M, hM, hsep⟩ := leaf_cut hc hg
    have near : ∀ w : ι → ℤ, (∀ u, |w u - v u| ≤ 3 * L.length) → Sep C (max G G') M w :=
      fun w hw => hsep.near fun u => by push_cast; exact hw u
    by_cases hu : Up C M
    · by_cases he : M ∈ E
      · exact Or.inr fun w hw => hE M he w ((near w hw).mono (le_max_right _ _))
      · refine Or.inl ⟨sh o M, List.mem_map.2 ⟨M, Finset.mem_toList.2 ?_, rfl⟩, fun w hw =>
          (ht M w ((near w hw).mono (le_max_left _ _))).1 hu⟩
        rw [rays, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hM, hu, he⟩
    · exact Or.inr fun w hw => (ht M w ((near w hw).mono (le_max_left _ _))).2 hu

end Gaps
