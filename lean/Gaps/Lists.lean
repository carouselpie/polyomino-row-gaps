import Mathlib

/-!
# Where to cut

Shapes are lists of bar counts. `NC l` says that no two consecutive rows are single bars. A list
of positive numbers either is `NC`, or splits in exactly one way as `β ++ l'` with `β` `NC`
ending in `1` and `l'` starting with `1`.
-/

namespace Gaps

/-- The number of gaps of a shape. -/
def gp (l : List ℕ) : ℕ := (l.map fun a => a - 1).sum

@[simp] theorem gp_nil : gp [] = 0 := rfl
@[simp] theorem gp_cons (a : ℕ) (l : List ℕ) : gp (a :: l) = (a - 1) + gp l := by simp [gp]
theorem gp_append (l m : List ℕ) : gp (l ++ m) = gp l + gp m := by simp [gp]

/-- No two consecutive `1`s. -/
def NC : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => ¬ (a = 1 ∧ b = 1) ∧ NC (b :: t)

theorem NC.tail {a : ℕ} {t : List ℕ} (h : NC (a :: t)) : NC t := by
  cases t with
  | nil => trivial
  | cons b t => exact h.2

theorem not_nc_append {β l : List ℕ} (h : β.getLast? = some 1) (h' : l.head? = some 1) :
    ¬ NC (β ++ l) := by
  induction β with
  | nil => simp at h
  | cons a β ih =>
    cases β with
    | nil =>
      cases l with
      | nil => simp at h'
      | cons b l =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h
        simp only [List.head?_cons, Option.some.injEq] at h'
        subst h; subst h'
        exact fun hn => hn.1 ⟨rfl, rfl⟩
    | cons b β =>
      intro hn
      exact ih (by simpa using h) hn.tail

theorem nc_split (l : List ℕ) : NC l ∨ ∃ β l', l = β ++ l' ∧ NC β ∧ β.getLast? = some 1 ∧
    l'.head? = some 1 := by
  induction l with
  | nil => exact Or.inl trivial
  | cons a l ih =>
    cases l with
    | nil => exact Or.inl trivial
    | cons b l =>
      by_cases hab : a = 1 ∧ b = 1
      · exact Or.inr ⟨[a], b :: l, rfl, trivial, by simp [hab.1], by simp [hab.2]⟩
      · rcases ih with ih | ⟨β, l', h1, h2, h3, h4⟩
        · exact Or.inl ⟨hab, ih⟩
        · refine Or.inr ⟨a :: β, l', by rw [h1]; rfl, ?_, ?_, h4⟩
          · cases β with
            | nil => simp at h3
            | cons c β =>
              have : b = c := by simpa using congrArg List.head? h1
              subst this; exact ⟨hab, h2⟩
          · cases β with
            | nil => simp at h3
            | cons c β => simpa using h3

theorem split_unique {β γ l m : List ℕ} (h : β ++ l = γ ++ m) (hβ : NC β) (hγ : NC γ)
    (h1 : β.getLast? = some 1) (h2 : γ.getLast? = some 1) (h3 : l.head? = some 1)
    (h4 : m.head? = some 1) : β = γ ∧ l = m := by
  rcases List.append_eq_append_iff.1 h with ⟨a, e1, e2⟩ | ⟨a, e1, e2⟩
  · cases a with
    | nil => simp at e1 e2; exact ⟨e1.symm, e2⟩
    | cons c a =>
      exfalso; rw [e1] at hγ
      exact not_nc_append h1 (by rw [e2] at h3; simpa using h3) hγ
  · cases a with
    | nil => simp at e1 e2; exact ⟨e1, e2.symm⟩
    | cons c a =>
      exfalso; rw [e1] at hβ
      exact not_nc_append h2 (by rw [e2] at h4; simpa using h4) hβ

/-- A segment with `g` gaps has at most `2g + 1` rows. -/
theorem nc_length {l : List ℕ} (h : NC l) (hpos : ∀ a ∈ l, 1 ≤ a) :
    l.length ≤ 2 * gp l + 1 ∧ (l.head? ≠ some 1 → l.length ≤ 2 * gp l) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih := ih h.tail fun b hb => hpos b (by simp [hb])
    have ha := hpos a (by simp)
    simp only [List.length_cons, gp_cons, List.head?_cons, ne_eq, Option.some.injEq]
    by_cases h1 : a = 1
    · refine ⟨?_, fun h' => absurd h1 h'⟩
      have : t.head? ≠ some 1 := by
        cases t with
        | nil => simp
        | cons b t => intro hb; exact h.1 ⟨h1, by simpa using hb⟩
      have := ih.2 this; omega
    · have := ih.1; omega

theorem le_gp {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ gp l + 1 := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rw [gp_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem finite_lists (N M : ℕ) : {l : List ℕ | l.length ≤ N ∧ ∀ a ∈ l, a ≤ M}.Finite := by
  refine ((List.finite_length_le (Fin (M + 1)) N).image (List.map Fin.val)).subset ?_
  rintro l ⟨h1, h2⟩
  refine ⟨l.pmap (fun a h => (⟨a, h⟩ : Fin (M + 1))) fun a ha => Nat.lt_succ_of_le (h2 a ha), ?_, ?_⟩
  · simpa using h1
  · rw [List.map_pmap]; simp

/-- Finitely many segment shapes have at most `k` gaps. -/
theorem finite_nc (k : ℕ) :
    {l : List ℕ | l ≠ [] ∧ NC l ∧ (∀ a ∈ l, 1 ≤ a) ∧ gp l ≤ k}.Finite := by
  refine (finite_lists (2 * k + 1) (k + 1)).subset ?_
  rintro l ⟨_, h1, h2, h3⟩
  exact ⟨by have := (nc_length h1 h2).1; omega, fun a ha => by have := le_gp ha; omega⟩

end Gaps
