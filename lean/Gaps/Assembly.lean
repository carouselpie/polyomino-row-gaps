import Gaps.Link
import Gaps.Lists

/-!
# Proposition B: assembly

`Cls s k` is the class of anchored polyominoes with `k` gaps whose shape satisfies `s`. Cutting at
the first pair of consecutive single-bar rows expresses its series through segments and through
the series `Top0 j`, `Top1 j` of polyominoes that start with a single bar. Solving for `Top0 k`, `Top1 k`
costs exactly one factor `D`.
-/

namespace Gaps
open PowerSeries

/-- The length of the top row. -/
def topLen (S : Finset Cell) : ℕ := (row S 0).card
/-- The length of the last row of a set of shape `l`. -/
def botLen (l : List ℕ) (S : Finset Cell) : ℕ := (row S ((l.length - 1 : ℕ) : ℤ)).card

/-- Anchored polyominoes with `k` gaps whose shape satisfies `s`. -/
abbrev Cls (s : List ℕ → Prop) (k : ℕ) := {S : Finset Cell // ∃ l, Shape S l ∧ s l ∧ gp l = k}

/-- The first row is a single bar. -/
def One (l : List ℕ) : Prop := l.head? = some 1

theorem card_row_le (S : Finset Cell) (r : ℤ) : (row S r).card ≤ S.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem Shape.length_le {S : Finset Cell} {l : List ℕ} (h : Shape S l) : l.length ≤ S.card := by
  have : Finset.range l.length ⊆ S.image fun x => x.1.toNat := by
    intro i hi
    obtain ⟨c, hc⟩ := h.row_nonempty (Finset.mem_range.1 hi)
    exact Finset.mem_image.2 ⟨_, mem_row.1 hc, by simp⟩
  simpa using (Finset.card_le_card this).trans Finset.card_image_le

theorem Shape.le_card {S : Finset Cell} {l : List ℕ} (h : Shape S l) : ∀ a ∈ l, a ≤ S.card := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [← h.bars i hi]
  exact (Finset.card_filter_le _ _).trans (card_row_le S i)

theorem graded_Cls (s : List ℕ → Prop) (k : ℕ) : Graded fun S : Cls s k => S.1.card := by
  have h : ∀ n, {S : Finset Cell | (∃ l, Shape S l) ∧ S.card = n}.Finite := by
    intro n
    refine ((finite_lists n n).biUnion fun l _ => (graded_shape l n).image Subtype.val).subset ?_
    rintro S ⟨⟨l, hl⟩, rfl⟩
    exact Set.mem_biUnion (show l ∈ {l : List ℕ | l.length ≤ S.card ∧ ∀ a ∈ l, a ≤ S.card} from
      ⟨hl.length_le, hl.le_card⟩) ⟨⟨S, hl⟩, rfl, rfl⟩
  intro n
  refine ((h n).preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨S, l, hl, _⟩ hn
  exact ⟨⟨l, hl⟩, hn⟩

/-- `Top0 j` and `Top1 j`: polyominoes with `j` gaps that start with a single bar, counted plainly and
weighted by the length of that bar. -/
noncomputable def Top0 (j : ℕ) : ℤ⟦X⟧ := GF (fun S : Cls One j => S.1.card) fun _ => 1
noncomputable def Top1 (j : ℕ) : ℤ⟦X⟧ := GF (fun S : Cls One j => S.1.card) fun S => (topLen S.1 : ℤ)

theorem topLen_pos {j : ℕ} (S : Cls One j) : 1 ≤ topLen S.1 := by
  obtain ⟨S, l, hl, h1, _⟩ := S
  exact (hl.top h1).1

/-! ### The cut -/

section Cut
variable (s : List ℕ → Prop) (k : ℕ)

/-- Shapes with no cut and exactly `k` gaps. -/
abbrev I1 := {β : List ℕ // (β ≠ [] ∧ NC β ∧ (∀ a ∈ β, 1 ≤ a) ∧ gp β ≤ k) ∧ gp β = k ∧ s β}
/-- Possible shapes of the part above the first cut. -/
abbrev I2 := {β : List ℕ // (β ≠ [] ∧ NC β ∧ (∀ a ∈ β, 1 ≤ a) ∧ gp β ≤ k) ∧
  β.getLast? = some 1 ∧ s β}

instance : Finite (I1 s k) := by
  have := (finite_nc k).to_subtype
  exact Finite.of_injective (fun β : I1 s k => (⟨β.1, β.2.1⟩ : {l : List ℕ | l ≠ [] ∧ NC l ∧
    (∀ a ∈ l, 1 ≤ a) ∧ gp l ≤ k})) fun a b h => Subtype.ext (by
    have h := congrArg (fun x => x.1) h; exact h)
instance : Finite (I2 s k) := by
  have := (finite_nc k).to_subtype
  exact Finite.of_injective (fun β : I2 s k => (⟨β.1, β.2.1⟩ : {l : List ℕ | l ≠ [] ∧ NC l ∧
    (∀ a ∈ l, 1 ≤ a) ∧ gp l ≤ k})) fun a b h => Subtype.ext (by
    have h := congrArg (fun x => x.1) h; exact h)

/-- What a cut polyomino is made of: the part above, the part below, and one of the
`bot + top - 1` overlapping positions. -/
abbrev Glued (β : List ℕ) (j : ℕ) :=
  Σ σ : {S : Finset Cell // Shape S β}, Σ S' : Cls One j, Fin (botLen β σ.1 + topLen S'.1 - 1)

/-- The column at which the lower part is placed. -/
def offset (β : List ℕ) (σ S' : Finset Cell) (i : ℕ) : ℤ :=
  lo (row σ ((β.length - 1 : ℕ) : ℤ)) - topLen S' + 1 + i

variable {s k}

theorem offset_ok {β : List ℕ} {j : ℕ} (x : Glued β j) :
    lo (row x.1.1 ((β.length - 1 : ℕ) : ℤ)) - (row x.2.1.1 0).card
        < offset β x.1.1 x.2.1.1 x.2.2 ∧
    offset β x.1.1 x.2.1.1 x.2.2 < lo (row x.1.1 ((β.length - 1 : ℕ) : ℤ))
        + (row x.1.1 ((β.length - 1 : ℕ) : ℤ)).card := by
  have h := x.2.2.2
  have h1 : topLen x.2.1.1 = (row x.2.1.1 0).card := rfl
  have h2 : botLen β x.1.1 = (row x.1.1 ((β.length - 1 : ℕ) : ℤ)).card := rfl
  unfold offset
  omega

/-- Assemble an object from its pieces. -/
def assemble (hs : ∀ β l, β ≠ [] → (s (β ++ l) ↔ s β)) :
    (Σ β : I1 s k, {S : Finset Cell // Shape S β.1}) ⊕ (Σ β : I2 s k, Glued β.1 (k - gp β.1)) →
      Cls s k
  | .inl ⟨β, S⟩ => ⟨S.1, β.1, S.2, β.2.2.2, β.2.2.1⟩
  | .inr ⟨β, x⟩ => ⟨glue β.1.length (offset β.1 x.1.1 x.2.1.1 x.2.2) x.1.1 x.2.1.1, by
      obtain ⟨l, hl, h1, h2⟩ := x.2.1.2
      refine ⟨β.1 ++ l, glue_shape x.1.2 hl β.2.2.1 h1 (offset_ok x).1 (offset_ok x).2,
        (hs _ _ β.2.1.1).2 β.2.2.2, ?_⟩
      rw [gp_append, h2]; have := β.2.1.2.2.2; omega⟩

theorem assemble_bijective (hs : ∀ β l, β ≠ [] → (s (β ++ l) ↔ s β)) :
    Function.Bijective (assemble (k := k) hs) := by
  constructor
  · have mix : ∀ (β : I1 s k) (S : {S : Finset Cell // Shape S β.1}) (γ : I2 s k)
        (x : Glued γ.1 (k - gp γ.1)),
        assemble hs (.inl ⟨β, S⟩) ≠ assemble hs (.inr ⟨γ, x⟩) := by
      intro β S γ x h
      have h : S.1 = glue γ.1.length (offset γ.1 x.1.1 x.2.1.1 x.2.2) x.1.1 x.2.1.1 :=
        congrArg Subtype.val h
      obtain ⟨l, hl, h1, _⟩ := x.2.1.2
      have h3 := glue_shape x.1.2 hl γ.2.2.1 h1 (offset_ok x).1 (offset_ok x).2
      rw [← h] at h3
      have := S.2.unique h3
      exact not_nc_append γ.2.2.1 h1 (this ▸ β.2.1.2.1)
    rintro (⟨β, S⟩ | ⟨β, x⟩) (⟨γ, T⟩ | ⟨γ, y⟩) h
    · have h : S.1 = T.1 := congrArg Subtype.val h
      obtain ⟨β, hβ⟩ := β; obtain ⟨γ, hγ⟩ := γ
      obtain ⟨S, hS⟩ := S; obtain ⟨T, hT⟩ := T
      simp only at h hS hT; subst h
      obtain rfl := hS.unique hT
      rfl
    · exact absurd h (mix _ _ _ _)
    · exact absurd h.symm (mix _ _ _ _)
    · have h : glue β.1.length (offset β.1 x.1.1 x.2.1.1 x.2.2) x.1.1 x.2.1.1
          = glue γ.1.length (offset γ.1 y.1.1 y.2.1.1 y.2.2) y.1.1 y.2.1.1 :=
        congrArg Subtype.val h
      obtain ⟨l, hl, h1, _⟩ := x.2.1.2
      obtain ⟨m, hm, g1, _⟩ := y.2.1.2
      have h3 := glue_shape x.1.2 hl β.2.2.1 h1 (offset_ok x).1 (offset_ok x).2
      have g3 := glue_shape y.1.2 hm γ.2.2.1 g1 (offset_ok y).1 (offset_ok y).2
      rw [h] at h3
      have e := (split_unique (h3.unique g3) β.2.1.2.1 γ.2.1.2.1 β.2.2.1 γ.2.2.1 h1 g1).1
      obtain ⟨β, hβ⟩ := β; obtain ⟨γ, hγ⟩ := γ
      simp only at e; subst e
      obtain ⟨⟨σ, hσ⟩, ⟨S, hS⟩, ⟨i, hi⟩⟩ := x
      obtain ⟨⟨τ, hτ⟩, ⟨T, hT⟩, ⟨j, hj⟩⟩ := y
      simp only at h hl hm
      obtain ⟨e1, e2, e3⟩ := glue_inj hσ hτ hl hm h
      subst e1; subst e2
      have : i = j := by unfold offset at e3; omega
      subst this
      rfl
  · rintro ⟨S, l, hl, h1, h2⟩
    rcases nc_split l with hn | ⟨β, l', rfl, hβ, h3, h4⟩
    · exact ⟨.inl ⟨⟨l, ⟨hl.ne, hn, hl.pos, h2.le⟩, h2, h1⟩, ⟨S, hl⟩⟩, rfl⟩
    · have hne : β ≠ [] := by rintro rfl; simp at h3
      obtain ⟨σ, S', q, a1, a2, a3, a4, a5⟩ := cut_shape hl h3 h4
      rw [gp_append] at h2
      have ht : topLen S' = (row S' 0).card := rfl
      have hb : botLen β σ = (row σ ((β.length - 1 : ℕ) : ℤ)).card := rfl
      let i : ℕ := (q - lo (row σ ((β.length - 1 : ℕ) : ℤ)) + topLen S' - 1).toNat
      have hi : i < botLen β σ + topLen S' - 1 := by simp only [i]; omega
      refine ⟨.inr ⟨⟨β, ⟨hne, hβ, fun a ha => hl.pos a (by simp [ha]), by omega⟩, h3,
        (hs _ _ hne).1 h1⟩, ⟨σ, a1⟩, ⟨S', l', a2, h4, by simp only; omega⟩, ⟨i, hi⟩⟩,
        Subtype.ext ?_⟩
      have : offset β σ S' i = q := by simp only [offset, i]; omega
      simp only [assemble, this]; exact a3.symm

end Cut

/-! ### The recursion -/

theorem GF_zero_size (n : ℕ) : GF (fun _ : Fin n => 0) (fun _ => 1) = C (n : ℤ) := by
  classical
  have hs : Graded fun _ : Fin n => 0 := fun _ => Set.toFinite _
  ext m
  rw [coeff_GF, coeff_C]
  split_ifs with h
  · subst h
    have : fib (fun _ : Fin n => 0) 0 = Finset.univ := by ext a; simp [mem_fib hs]
    simp [this]
  · refine Finset.sum_eq_zero fun a ha => ?_
    rw [mem_fib hs] at ha; exact absurd ha.symm h

/-- The lower part, together with its position, seen from a bottom row of length `n ≥ 1`. -/
theorem lower_part (n j : ℕ) (hn : 1 ≤ n) :
    Graded (fun x : Σ S' : Cls One j, Fin (n + topLen S'.1 - 1) => x.1.1.card) ∧
    GF (fun x : Σ S' : Cls One j, Fin (n + topLen S'.1 - 1) => x.1.1.card) (fun _ => 1)
      = C (n : ℤ) * Top0 j + C 1 * (Top1 j - Top0 j) := by
  have h := GF_bind (graded_Cls One j) (γ := fun S' => Fin (n + topLen S'.1 - 1))
    (t := fun _ _ => 0) (fun _ _ => Set.toFinite _) (fun _ => 1)
    (fun S' => ((n + topLen S'.1 - 1 : ℕ) : ℤ)) (fun _ => 0) 1 0
    (fun S' => by rw [GF_zero_size]; simp)
  refine ⟨h.1, h.2.trans ?_⟩
  have e : (fun S' : Cls One j => (1 : ℤ) * ((n + topLen S'.1 - 1 : ℕ) : ℤ))
      = fun S' => (n : ℤ) * 1 + ((topLen S'.1 : ℤ) - 1) := by
    funext S'
    have := topLen_pos S'
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e, GF_add, GF_const_mul, GF_sub]
  simp [Top0, Top1]

/-- The moments of the segments of shape `β`. -/
noncomputable def M (β : List ℕ) (f : Finset Cell → ℤ) : ℤ⟦X⟧ :=
  GF (fun S : {S : Finset Cell // Shape S β} => S.1.card) fun S => f S.1

/-- **The product formula** of Proposition B, one cut at a time. -/
theorem cut_series {s : List ℕ → Prop} (hs : ∀ β l, β ≠ [] → (s (β ++ l) ↔ s β)) (k : ℕ)
    [Fintype (I1 s k)] [Fintype (I2 s k)]
    {f : Finset Cell → ℤ} (hf : ∀ S S', row S 0 = row S' 0 → f S = f S') :
    GF (fun S : Cls s k => S.1.card) (fun S => f S.1)
      = ∑ β : I1 s k, M β.1 f
        + ∑ β : I2 s k, (M β.1 (fun S => f S * botLen β.1 S) * Top0 (k - gp β.1)
            + M β.1 (fun S => f S * 1) * (Top1 (k - gp β.1) - Top0 (k - gp β.1))) := by
  have g1 : ∀ β : I1 s k, Graded fun S : {S : Finset Cell // Shape S β.1} => S.1.card :=
    fun β => graded_shape _
  have low : ∀ (β : I2 s k) (σ : {S : Finset Cell // Shape S β.1}), _ := fun β σ =>
    lower_part (botLen β.1 σ.1) (k - gp β.1) (σ.2.bot β.2.2.1).1
  have g2 := fun β : I2 s k => GF_bind (graded_shape β.1) (fun σ => (low β σ).1)
    (fun σ => f σ.1) (fun σ => (botLen β.1 σ.1 : ℤ)) (fun _ => 1) (Top0 (k - gp β.1))
    (Top1 (k - gp β.1) - Top0 (k - gp β.1)) (fun σ => (low β σ).2)
  have hg := (Graded.sigma g1).sum (Graded.sigma fun β => (g2 β).1)
  rw [← GF_equiv hg (Equiv.ofBijective _ (assemble_bijective (k := k) hs))
    (f := Sum.elim (fun x => f x.2.1) (fun x => f x.2.1.1)), GF_sum (Graded.sigma g1)
      (Graded.sigma fun β => (g2 β).1)]
  · congr 1
    · simp only [Sum.elim_inl]
      exact GF_sigma g1 (fun x => f x.2.1)
    · simp only [Sum.elim_inr]
      rw [GF_sigma (fun β => (g2 β).1) (fun x => f x.2.1.1)]
      exact Finset.sum_congr rfl fun β _ => (g2 β).2
  · rintro (⟨β, S⟩ | ⟨β, x⟩)
    · rfl
    · obtain ⟨l, hl, _⟩ := x.2.1.2
      exact card_glue (fun y hy => (x.1.2.rows y hy).2) (fun y hy => (hl.rows y hy).1)
  · rintro (⟨β, S⟩ | ⟨β, x⟩)
    · rfl
    · obtain ⟨l, hl, _⟩ := x.2.1.2
      refine hf _ _ ?_
      ext c
      have := x.1.2.length_pos
      rw [mem_row, mem_row]
      simp only [Equiv.ofBijective_apply, assemble]
      rw [← mem_glue_lt (β := β.1) (q := offset β.1 x.1.1 x.2.1.1 x.2.2)
        (fun y hy => (x.1.2.rows y hy).2) (fun y hy => (hl.rows y hy).1)]
      exact ⟨fun h => ⟨h, by simp only; omega⟩, fun h => h.1⟩

end Gaps
