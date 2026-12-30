import Gaps.Rows

/-!
# The bars of one row

A finite set of integers with `n` bars is the same as a chain
`s 0 ≤ e 0, e 0 + 2 ≤ s 1 ≤ e 1, …` of `n` intervals.
-/

namespace Gaps

/-- Starts and ends of `n` separated intervals, from left to right. -/
structure Chain {n : ℕ} (s e : Fin n → ℤ) : Prop where
  le : ∀ j, s j ≤ e j
  sep : ∀ (j : Fin n) (h : j.1 + 1 < n), e j + 2 ≤ s ⟨j.1 + 1, h⟩

namespace Chain
variable {n : ℕ} {s e : Fin n → ℤ}

theorem lt (h : Chain s e) {j k : Fin n} (hjk : j < k) : e j + 2 ≤ s k := by
  have key : ∀ (m : ℕ) (hm : j.1 + 1 + m < n), e j + 2 ≤ s ⟨j.1 + 1 + m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact h.sep j hm
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h.le ⟨j.1 + 1 + m, by omega⟩
      have h3 : e ⟨j.1 + 1 + m, by omega⟩ + 2 ≤ s ⟨j.1 + 1 + (m + 1), hm⟩ :=
        h.sep ⟨j.1 + 1 + m, by omega⟩ hm
      omega
  have hjk : j.1 < k.1 := hjk
  have := key (k.1 - (j.1 + 1)) (by omega)
  have e1 : (⟨j.1 + 1 + (k.1 - (j.1 + 1)), by omega⟩ : Fin n) = k := Fin.ext (by simp only; omega)
  rwa [e1] at this

/-- Two bars that contain the same point, or neighbouring points, are equal. -/
theorem eq_of_near (h : Chain s e) {j k : Fin n} {c d : ℤ} (hj : s j ≤ c ∧ c ≤ e j)
    (hk : s k ≤ d ∧ d ≤ e k) (hcd : d - c ≤ 1) (hdc : c - d ≤ 1) : j = k := by
  rcases lt_trichotomy j k with hl | hl | hl
  · have := h.lt hl; omega
  · exact hl
  · have := h.lt hl; omega

theorem strictMono_s (h : Chain s e) : StrictMono s := fun j k hjk => by
  have := h.lt hjk; have := h.le j; omega
theorem strictMono_e (h : Chain s e) : StrictMono e := fun j k hjk => by
  have := h.lt hjk; have := h.le k; omega

/-- The set determines the chain. -/
theorem unique {s' e' : Fin n → ℤ} (h : Chain s e) (h' : Chain s' e')
    (hT : ∀ c, (∃ j, s j ≤ c ∧ c ≤ e j) ↔ ∃ j, s' j ≤ c ∧ c ≤ e' j) : s = s' ∧ e = e' := by
  have start : ∀ {s e : Fin n → ℤ}, Chain s e → ∀ c, c ∈ Set.range s ↔
      (∃ j, s j ≤ c ∧ c ≤ e j) ∧ ¬ ∃ j, s j ≤ c - 1 ∧ c - 1 ≤ e j := by
    intro s e h c
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j, le_rfl, h.le j⟩, fun ⟨k, hk⟩ => ?_⟩
      have := h.eq_of_near ⟨le_rfl, h.le j⟩ hk (by omega) (by omega)
      subst this; omega
    · rintro ⟨⟨j, hj⟩, hn⟩
      refine ⟨j, ?_⟩
      by_contra hc
      exact hn ⟨j, by omega, by omega⟩
  have stop : ∀ {s e : Fin n → ℤ}, Chain s e → ∀ c, c ∈ Set.range e ↔
      (∃ j, s j ≤ c ∧ c ≤ e j) ∧ ¬ ∃ j, s j ≤ c + 1 ∧ c + 1 ≤ e j := by
    intro s e h c
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j, h.le j, le_rfl⟩, fun ⟨k, hk⟩ => ?_⟩
      have := h.eq_of_near ⟨h.le j, le_rfl⟩ hk (by omega) (by omega)
      subst this; omega
    · rintro ⟨⟨j, hj⟩, hn⟩
      refine ⟨j, ?_⟩
      by_contra hc
      exact hn ⟨j, by omega, by omega⟩
  constructor
  · refine (h.strictMono_s.range_inj_of_wellFoundedLT h'.strictMono_s).1 (Set.ext fun c => ?_)
    rw [start h, start h', hT, hT]
  · refine (h.strictMono_e.range_inj_of_wellFoundedLT h'.strictMono_e).1 (Set.ext fun c => ?_)
    rw [stop h, stop h', hT, hT]

/-- The number of bars of the union of the intervals. -/
theorem nb_eq (h : Chain s e) {T : Finset ℤ} (hT : ∀ c, c ∈ T ↔ ∃ j, s j ≤ c ∧ c ≤ e j) :
    nb T = n := by
  have : T.filter (fun c => c - 1 ∉ T) = Finset.univ.image s := by
    ext c
    simp only [Finset.mem_filter, hT, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hj⟩, hn⟩
      refine ⟨j, ?_⟩
      by_contra hc
      exact hn ⟨j, by omega, by omega⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j, le_rfl, h.le j⟩, fun ⟨k, hk⟩ => ?_⟩
      have := h.eq_of_near ⟨le_rfl, h.le j⟩ hk (by omega) (by omega)
      subst this; omega
  rw [nb, this, Finset.card_image_of_injective _ h.strictMono_s.injective, Finset.card_univ,
    Fintype.card_fin]

end Chain

/-- Every finite set of integers is a chain of intervals. -/
theorem exists_chain (n : ℕ) (T : Finset ℤ) (h : nb T = n) :
    ∃ s e : Fin n → ℤ, Chain s e ∧ ∀ c, c ∈ T ↔ ∃ j, s j ≤ c ∧ c ≤ e j := by
  induction n generalizing T with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, ⟨fun j => j.elim0, fun j => j.elim0⟩, fun c => ?_⟩
    refine ⟨fun hc => ?_, fun ⟨j, _⟩ => j.elim0⟩
    exfalso
    have hne : T.Nonempty := ⟨c, hc⟩
    have : T.min' hne ∈ T.filter fun c => c - 1 ∉ T :=
      Finset.mem_filter.2 ⟨T.min'_mem hne, fun h => by have := T.min'_le _ h; omega⟩
    rw [nb, Finset.card_eq_zero] at h
    rw [h] at this; simp at this
  | succ n ih =>
    have hne : T.Nonempty := nb_pos (by omega)
    set p := T.min' hne with hp
    have hpT : p ∈ T := T.min'_mem hne
    have hmin : ∀ c ∈ T, p ≤ c := fun c hc => T.min'_le c hc
    have hEne : (T.filter fun c => c + 1 ∉ T).Nonempty :=
      ⟨T.max' hne, Finset.mem_filter.2 ⟨T.max'_mem hne, fun h => by
        have := T.le_max' _ h; omega⟩⟩
    set q := (T.filter fun c => c + 1 ∉ T).min' hEne with hq
    obtain ⟨hqT, hq1⟩ := Finset.mem_filter.1 ((T.filter fun c => c + 1 ∉ T).min'_mem hEne)
    rw [← hq] at hqT hq1
    have hqmin : ∀ c ∈ T, c + 1 ∉ T → q ≤ c := fun c hc h =>
      Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hc, h⟩)
    have hrun : ∀ m : ℕ, p + m ≤ q → p + m ∈ T := by
      intro m
      induction m with
      | zero => intro _; simpa using hpT
      | succ m ihm =>
        intro hm
        by_contra hc
        have h1 := ihm (by push_cast at hm; omega)
        have := hqmin _ h1 (by rw [add_assoc]; exact_mod_cast hc)
        push_cast at hm; omega
    have hpq : p ≤ q := hmin q hqT
    let T' := T.filter fun c => q < c
    have hT' : ∀ c, c ∈ T' ↔ c ∈ T ∧ q < c := fun c => by simp [T']
    have hnb : nb T' = n := by
      have : T.filter (fun c => c - 1 ∉ T) = insert p (T'.filter fun c => c - 1 ∉ T') := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_insert, hT']
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hc : c ≤ q
          · left
            by_contra hne
            have h3 := hmin c h1
            have := hrun (c - 1 - p).toNat (by omega)
            rw [show p + ((c - 1 - p).toNat : ℤ) = c - 1 by omega] at this
            exact h2 this
          · exact Or.inr ⟨⟨h1, by omega⟩, fun h => h2 h.1⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨hpT, fun h => by have := hmin _ h; omega⟩
          · refine ⟨h1, fun h => ?_⟩
            by_cases hc : c - 1 = q
            · exact hq1 (by rw [← hc]; simpa using h1)
            · exact h3 ⟨h, by omega⟩
      rw [nb, this, Finset.card_insert_of_notMem] at h
      · exact Nat.succ_injective h
      · simp only [Finset.mem_filter, hT']; omega
    obtain ⟨s, e, hc, hm⟩ := ih T' hnb
    have hs0 : ∀ j, q + 2 ≤ s j := fun j => by
      have h1 := (hT' (s j)).1 ((hm _).2 ⟨j, le_rfl, hc.le j⟩)
      by_contra h
      exact hq1 (by rw [show q + 1 = s j by omega]; exact h1.1)
    refine ⟨Fin.cons p s, Fin.cons q e, ⟨fun j => ?_, fun j hj => ?_⟩, fun c => ?_⟩
    · induction j using Fin.cases with
      | zero => simpa using hpq
      | succ j => simpa using hc.le j
    · induction j using Fin.cases with
      | zero =>
        have : (⟨(0 : Fin (n + 1)).1 + 1, hj⟩ : Fin (n + 1)) = Fin.succ ⟨0, by simpa using hj⟩ := rfl
        rw [this, Fin.cons_succ, Fin.cons_zero]; exact hs0 _
      | succ j =>
        have h' : j.1 + 1 < n := by simpa using hj
        have : (⟨(Fin.succ j).1 + 1, hj⟩ : Fin (n + 1)) = Fin.succ ⟨j.1 + 1, h'⟩ := rfl
        rw [this, Fin.cons_succ, Fin.cons_succ]; exact hc.sep j h'
    · rw [Fin.exists_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← hm, hT']
      constructor
      · intro h
        by_cases hcq : c ≤ q
        · exact Or.inl ⟨hmin c h, hcq⟩
        · exact Or.inr ⟨h, by omega⟩
      · rintro (⟨h1, h2⟩ | h)
        · have := hrun (c - p).toNat (by omega)
          rwa [show p + ((c - p).toNat : ℤ) = c by omega] at this
        · exact h.1

end Gaps
