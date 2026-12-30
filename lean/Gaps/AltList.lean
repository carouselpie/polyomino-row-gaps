import Gaps.TreeValue

/-!
# Alternating shapes as lists of rows with 2 or 3 bars

`alt ts` has one gapped row for each entry of `ts` (`true` for 3 bars), the last one first.
Products and sums over the bars of a shape become recursions over `ts`.
-/

namespace Gaps

def alt : List Bool → List ℕ
  | [] => [1]
  | b :: ts => alt ts ++ [if b = true then 3 else 2, 1]

/-- The number of gaps. -/
def gs : List Bool → ℕ
  | [] => 0
  | b :: ts => gs ts + if b = true then 2 else 1

theorem alt_length (ts : List Bool) : (alt ts).length = 2 * ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons b ts ih => simp only [alt, List.length_append, List.length_cons, List.length_nil, ih]; omega

theorem alt_gp (ts : List Bool) : gp (alt ts) = gs ts := by
  induction ts with
  | nil => rfl
  | cons b ts ih => rw [alt, gp_append, ih, gs]; cases b <;> simp

theorem alt_ne (ts : List Bool) : alt ts ≠ [] := fun h => by
  have := alt_length ts; rw [h] at this; simp at this

theorem alt_pos (ts : List Bool) : ∀ a ∈ alt ts, 1 ≤ a := by
  induction ts with
  | nil => simp [alt]
  | cons b ts ih =>
    intro a h
    rw [alt, List.mem_append] at h
    rcases h with h | h
    · exact ih a h
    · cases b <;> simp at h <;> omega

theorem alt_head (ts : List Bool) : (alt ts).head? = some 1 := by
  induction ts with
  | nil => rfl
  | cons b ts ih => rw [alt, List.head?_append, ih]; rfl

theorem alt_last (ts : List Bool) : (alt ts).getLast? = some 1 := by
  cases ts with
  | nil => rfl
  | cons b ts => rw [alt, List.getLast?_append]; simp

theorem alt_getD_lt (b : Bool) (ts : List Bool) {i : ℕ} (h : i < 2 * ts.length + 1) :
    (alt (b :: ts)).getD i 0 = (alt ts).getD i 0 := by
  rw [alt, List.getD_append _ _ _ _ (by rw [alt_length]; exact h)]
theorem alt_getD_1 (b : Bool) (ts : List Bool) :
    (alt (b :: ts)).getD (2 * ts.length + 1) 0 = if b = true then 3 else 2 := by
  rw [alt, List.getD_append_right _ _ _ _ (by rw [alt_length]), alt_length]; simp

theorem alt_Alt (ts : List Bool) : Alt (alt ts) := by
  refine ⟨by rw [alt_length]; omega, ?_⟩
  have key : ∀ i, i < (alt ts).length → (i % 2 = 0 → (alt ts).getD i 0 = 1) ∧
      (i % 2 = 1 → (alt ts).getD i 0 = 2 ∨ (alt ts).getD i 0 = 3) := by
    induction ts with
    | nil => intro i hi; have : i = 0 := by simpa [alt] using hi
             subst this; simp [alt]
    | cons b ts ih =>
      intro i hi
      rw [alt_length, List.length_cons] at hi
      by_cases h1 : i < 2 * ts.length + 1
      · rw [alt_getD_lt b ts h1]; exact ih i (by rw [alt_length]; exact h1)
      · by_cases h2 : i = 2 * ts.length + 1
        · subst h2; rw [alt_getD_1]
          exact ⟨fun h => by omega, fun _ => by cases b <;> simp⟩
        · obtain rfl : i = 2 * ts.length + 1 + 1 := by omega
          refine ⟨fun _ => ?_, fun h => by omega⟩
          rw [alt, List.getD_append_right _ _ _ _ (by rw [alt_length]; omega), alt_length]
          simp
  intro i hi
  have := key i hi
  rwa [List.getD_eq_getElem _ _ hi] at this

theorem nc_of {l : List ℕ} (h : ∀ i (hi : i + 1 < l.length), ¬ (l[i] = 1 ∧ l[i + 1] = 1)) : NC l := by
  induction l with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      exact ⟨h 0 (by simp), ih fun i hi => h (i + 1) (by simpa using hi)⟩

theorem Alt.nc {l : List ℕ} (h : Alt l) : NC l := nc_of fun i hi ⟨h1, h2⟩ => by
  rcases Nat.mod_two_eq_zero_or_one i with he | he
  · have := (h.2 (i + 1) hi).2 (by omega); omega
  · have := (h.2 i (by omega)).2 he; omega

theorem exists_alt : ∀ (n : ℕ) (l : List ℕ), l.length = n → Alt l → ∃ ts, l = alt ts := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn h
    have ho := h.1
    by_cases h1 : l.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h1
      have := (h.2 0 (by simp)).1 rfl
      exact ⟨[], by simpa [alt] using this⟩
    · have hlen : 3 ≤ l.length := by omega
      have e : l = l.take (l.length - 2) ++ [l[l.length - 2]'(by omega), l[l.length - 1]'(by omega)] := by
        apply List.ext_getElem
        · simp; omega
        · intro i hi hi'
          by_cases h2 : i < l.length - 2
          · rw [List.getElem_append_left (by simp; omega)]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            by_cases h3 : i = l.length - 2
            · subst h3; simp [List.length_take]
            · obtain rfl : i = l.length - 1 := by omega
              have : l.length - 1 - (l.take (l.length - 2)).length = 1 := by simp; omega
              simp only [this]; rfl
      obtain ⟨ts, hts⟩ := ih (l.length - 2) (by omega) (l.take (l.length - 2)) (by simp)
        ⟨by simp; omega, fun i hi => by
          have hi' : i < l.length := by simp at hi; omega
          simpa using h.2 i hi'⟩
      have a1 := (h.2 (l.length - 1) (by omega)).1 (by omega)
      have a2 := (h.2 (l.length - 2) (by omega)).2 (by omega)
      rcases a2 with a2 | a2
      · exact ⟨false :: ts, by rw [e, a1, a2, hts]; simp [alt]⟩
      · exact ⟨true :: ts, by rw [e, a1, a2, hts]; simp [alt]⟩

theorem alt_inj : Function.Injective alt := by
  intro ts
  induction ts with
  | nil =>
    intro ts' h
    cases ts' with
    | nil => rfl
    | cons b t => have := congrArg List.length h; rw [alt_length, alt_length] at this; simp at this
  | cons b ts ih =>
    intro ts' h
    cases ts' with
    | nil => have := congrArg List.length h; rw [alt_length, alt_length] at this; simp at this
    | cons c t =>
      have hl := congrArg List.length h
      rw [alt_length, alt_length] at hl
      obtain ⟨h1, h2⟩ := List.append_inj h (by rw [alt_length, alt_length]; simpa using hl)
      rw [ih h1]
      cases b <;> cases c <;> simp at h2 ⊢

/-! ### Products over bars -/

/-- The factor of a row with `a` bars, for given factors of single, outer and middle bars. -/
@[to_additive rowS]
def rowP {R : Type*} [CommMonoid R] (f1 f2 f3 : ℕ → R) (i a : ℕ) : R :=
  if i % 2 = 0 then f1 i else if a = 3 then f2 i * f3 i * f2 i else f2 i * f2 i

@[to_additive]
theorem prod_bars {R : Type*} [CommMonoid R] {l : List ℕ} (ha : Alt l) (F : Bar l → R)
    (f1 f2 f3 : ℕ → R) (h1 : ∀ B : Bar l, B.1.1 % 2 = 0 → F B = f1 B.1.1)
    (h2 : ∀ B : Bar l, B.1.1 % 2 = 1 → IsFst B ∨ IsLst B → F B = f2 B.1.1)
    (h3 : ∀ B : Bar l, B.1.1 % 2 = 1 → ¬ IsFst B → ¬ IsLst B → F B = f3 B.1.1) :
    ∏ B, F B = ∏ i ∈ Finset.range l.length, rowP f1 f2 f3 i (l.getD i 0) := by
  rw [Fintype.prod_sigma, Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ i.2]
  have p1 : ∀ (n : ℕ) (h : n = 1) (G : Fin n → R), ∏ j, G j = G ⟨0, by omega⟩ := by
    rintro n rfl G; simp
  have p2 : ∀ (n : ℕ) (h : n = 2) (G : Fin n → R), ∏ j, G j = G ⟨0, by omega⟩ * G ⟨1, by omega⟩ := by
    rintro n rfl G; rw [Fin.prod_univ_two]; rfl
  have p3 : ∀ (n : ℕ) (h : n = 3) (G : Fin n → R), ∏ j, G j =
      G ⟨0, by omega⟩ * G ⟨1, by omega⟩ * G ⟨2, by omega⟩ := by
    rintro n rfl G; rw [Fin.prod_univ_three]; rfl
  unfold rowP
  rcases Nat.mod_two_eq_zero_or_one i.1 with he | he
  · rw [ite_eq_left he, p1 _ ((ha.2 _ i.2).1 he)]; exact h1 _ he
  · rw [ite_eq_right (by omega)]
    rcases (ha.2 _ i.2).2 he with h | h
    · rw [ite_eq_right (by omega), p2 _ h, h2 ⟨i, ⟨0, by omega⟩⟩ he (Or.inl rfl),
        h2 ⟨i, ⟨1, by omega⟩⟩ he (Or.inr (by
        change 1 + 1 = l[i.1]'i.2; omega))]
    · rw [ite_eq_left h, p3 _ h, h2 ⟨i, ⟨0, by omega⟩⟩ he (Or.inl rfl),
        h2 ⟨i, ⟨2, by omega⟩⟩ he (Or.inr (by
        change 2 + 1 = l[i.1]'i.2; omega)), h3 ⟨i, ⟨1, by omega⟩⟩ he (fun h => absurd h (by change ¬ (1 = 0); omega))
        (fun h' => by have h' : 1 + 1 = l[i.1]'i.2 := h'; omega)]

/-- Over an alternating list, a product over the rows is a recursion. -/
@[to_additive]
theorem prod_rows_cons {R : Type*} [CommMonoid R] (f1 f2 f3 : ℕ → R) (b : Bool) (ts : List Bool) :
    ∏ i ∈ Finset.range (alt (b :: ts)).length, rowP f1 f2 f3 i ((alt (b :: ts)).getD i 0) =
      (∏ i ∈ Finset.range (alt ts).length, rowP f1 f2 f3 i ((alt ts).getD i 0)) *
        (if b = true then f2 (2 * ts.length + 1) * f3 (2 * ts.length + 1) * f2 (2 * ts.length + 1)
          else f2 (2 * ts.length + 1) * f2 (2 * ts.length + 1)) * f1 (2 * ts.length + 2) := by
  rw [alt_length, List.length_cons, show 2 * (ts.length + 1) + 1 = 2 * ts.length + 1 + 1 + 1 by ring,
    Finset.prod_range_succ, Finset.prod_range_succ, alt_getD_1, ← alt_length ts]
  congr 1
  · congr 1
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [alt_getD_lt b ts (by rw [← alt_length]; exact Finset.mem_range.1 hi)]
    · unfold rowP; rw [alt_length, ite_eq_right (by omega)]; cases b <;> simp
  · unfold rowP; rw [ite_eq_left (by omega)]

end Gaps
