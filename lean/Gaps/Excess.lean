import Mathlib

/-!
# The excess argument

Rows `0, …, n - 1` with excess `x i`. Only a row in `I` with neither `P` nor `Q` has negative
excess, namely `-1`, and its neighbours in `I` have excess at least `1`. So the total is at least
`-1`, and equality forces the rows to alternate.
-/

namespace Gaps

structure Rows (n : ℕ) (x : ℕ → ℤ) (I P Q one : ℕ → Prop) : Prop where
  out : ∀ i < n, ¬ I i → 0 ≤ x i
  neg : ∀ i < n, I i → ¬ P i → ¬ Q i → x i = -1
  nonneg : ∀ i < n, I i → P i ∨ Q i → 0 ≤ x i
  pos : ∀ i < n, I i → P i → Q i → 1 ≤ x i
  linkP : ∀ i, i + 1 < n → I i → I (i + 1) → P i ∨ P (i + 1)
  linkQ : ∀ i, i + 1 < n → I i → I (i + 1) → Q i ∨ Q (i + 1)
  conv : ∀ i j k, i < j → j < k → k < n → I i → I k → I j

namespace Rows
variable {n : ℕ} {x : ℕ → ℤ} {I P Q one : ℕ → Prop}

/-- The total up to a row. -/
def T (x : ℕ → ℤ) (r : ℕ) : ℤ := ∑ i ∈ Finset.range r, x i
theorem T_succ (r : ℕ) : T x (r + 1) = T x r + x r := Finset.sum_range_succ _ _
theorem T_zero : T x 0 = 0 := rfl

theorem inv (h : Rows n x I P Q one) (r : ℕ) (hr : r < n) :
    0 ≤ T x (r + 1) ∨ (-1 ≤ T x (r + 1) ∧ I r ∧ ¬ P r ∧ ¬ Q r) ∨
      (-1 ≤ T x (r + 1) ∧ ¬ I r ∧ ∃ i < r, I i) := by
  induction r with
  | zero =>
    rw [T_succ, T_zero]
    by_cases hI : I 0
    · by_cases hP : P 0 ∨ Q 0
      · left; have := h.nonneg 0 hr hI hP; omega
      · push Not at hP; right; left; have := h.neg 0 hr hI hP.1 hP.2
        exact ⟨by omega, hI, hP.1, hP.2⟩
    · left; have := h.out 0 hr hI; omega
  | succ r ih =>
    have ih := ih (by omega)
    rw [T_succ]
    by_cases hI : I (r + 1)
    · rcases ih with ih | ⟨ih, a, b, c⟩ | ⟨ih, a, i, hi, b⟩
      · by_cases hP : P (r + 1) ∨ Q (r + 1)
        · left; have := h.nonneg _ hr hI hP; omega
        · push Not at hP; right; left; have := h.neg _ hr hI hP.1 hP.2
          exact ⟨by omega, hI, hP.1, hP.2⟩
      · have := h.pos _ hr hI ((h.linkP r hr a hI).resolve_left b) ((h.linkQ r hr a hI).resolve_left c)
        left; omega
      · exact absurd (h.conv i r (r + 1) hi (by omega) hr b hI) a
    · have := h.out _ hr hI
      rcases ih with ih | ⟨ih, a, b, c⟩ | ⟨ih, a, i, hi, b⟩
      · left; omega
      · exact Or.inr (Or.inr ⟨by omega, hI, r, by omega, a⟩)
      · exact Or.inr (Or.inr ⟨by omega, hI, i, by omega, b⟩)

theorem T_ge (h : Rows n x I P Q one) (r : ℕ) (hr : r ≤ n) : -1 ≤ T x r := by
  cases r with
  | zero => rw [T_zero]; norm_num
  | succ r => rcases h.inv r (by omega) with h | h | h <;> [omega; exact h.1; exact h.1]

/-- The alternating pattern. -/
def Pat (x : ℕ → ℤ) (I P Q : ℕ → Prop) (i : ℕ) : Prop :=
  I i ∧ (i % 2 = 0 → ¬ P i ∧ ¬ Q i) ∧ (i % 2 = 1 → P i ∧ Q i ∧ x i = 1)

theorem back (h : Rows n x I P Q one) (h1 : ∀ i < n, I i → ¬ P i → ¬ Q i → one i)
    (h2 : ∀ i < n, ¬ I i → x i = 0 → one i) (h3 : ∀ i, i + 1 < n → one i → ¬ one (i + 1))
    (r : ℕ) (hr : r < n) (hT : T x (r + 1) = -1) (hI : I r) (hP : ¬ P r) (hQ : ¬ Q r) :
    r % 2 = 0 ∧ ∀ i ≤ r, Pat x I P Q i := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  have hx := h.neg r hr hI hP hQ
  rw [T_succ] at hT
  rcases r with _ | _ | r
  · refine ⟨rfl, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact ⟨hI, fun _ => ⟨hP, hQ⟩, fun h => by omega⟩
  · exfalso
    rw [T_succ, T_zero] at hT
    by_cases hI0 : I 0
    · have := h.pos 0 (by omega) hI0 ((h.linkP 0 hr hI0 hI).resolve_right hP)
        ((h.linkQ 0 hr hI0 hI).resolve_right hQ)
      omega
    · exact h3 0 hr (h2 0 (by omega) hI0 (by omega)) (h1 _ hr hI hP hQ)
  · have hinv := h.inv r (by omega)
    rw [T_succ] at hT
    by_cases hI1 : I (r + 1)
    · have p1 := (h.linkP (r + 1) hr hI1 hI).resolve_right hP
      have q1 := (h.linkQ (r + 1) hr hI1 hI).resolve_right hQ
      have := h.pos (r + 1) (by omega) hI1 p1 q1
      rcases hinv with hh | ⟨hh, a, b, c⟩ | ⟨hh, a, i, hi, b⟩
      · omega
      · obtain ⟨e, hpat⟩ := ih r (by omega) (by omega) (by omega) a b c
        refine ⟨by omega, fun i hi => ?_⟩
        rcases Nat.lt_or_ge r i with hri | hri
        · rcases (show i = r + 1 ∨ i = r + 1 + 1 by omega) with rfl | rfl
          · exact ⟨hI1, fun h => by omega, fun _ => ⟨p1, q1, by omega⟩⟩
          · exact ⟨hI, fun _ => ⟨hP, hQ⟩, fun h => by omega⟩
        · exact hpat i hri
      · exact absurd (h.conv i r (r + 1) hi (by omega) (by omega) b hI1) a
    · exfalso
      have h0 := h.out (r + 1) (by omega) hI1
      rcases hinv with hh | ⟨hh, a, b, c⟩ | ⟨hh, a, i, hi, b⟩
      · exact h3 (r + 1) hr (h2 _ (by omega) hI1 (by omega)) (h1 _ hr hI hP hQ)
      · exact hI1 (h.conv r (r + 1) (r + 1 + 1) (by omega) (by omega) hr a hI)
      · exact hI1 (h.conv i (r + 1) (r + 1 + 1) (by omega) (by omega) hr b hI)

/-- Equality: the rows alternate. -/
theorem eq_case (h : Rows n x I P Q one) (h1 : ∀ i < n, I i → ¬ P i → ¬ Q i → one i)
    (h2 : ∀ i < n, ¬ I i → x i = 0 → one i) (h3 : ∀ i, i + 1 < n → one i → ¬ one (i + 1))
    (hT : T x n = -1) : n % 2 = 1 ∧ ∀ i < n, Pat x I P Q i := by
  rcases n with _ | n
  · rw [T_zero] at hT; omega
  rcases h.inv n (by omega) with hh | ⟨_, a, b, c⟩ | ⟨_, a, i, hi, b⟩
  · omega
  · obtain ⟨e, hp⟩ := h.back h1 h2 h3 n (by omega) hT a b c
    exact ⟨by omega, fun i hi => hp i (by omega)⟩
  · exfalso
    rcases n with _ | n
    · omega
    have h0 := h.out (n + 1) (by omega) a
    have t1 := h.T_ge (n + 1) (by omega)
    have t0 := h.T_ge n (by omega)
    rw [T_succ] at hT
    have o1 := h2 (n + 1) (by omega) a (by omega)
    refine h3 n (by omega) ?_ o1
    rcases h.inv n (by omega) with hh | ⟨_, a', b', c'⟩ | ⟨_, a', _⟩
    · omega
    · exact h1 n (by omega) a' b' c'
    · have := h.out n (by omega) a'
      rw [T_succ] at hT t1
      exact h2 n (by omega) a' (by omega)

end Rows
end Gaps
