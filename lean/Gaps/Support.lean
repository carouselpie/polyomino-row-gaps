import Gaps.Shift

/-!
# The finite-support lemma

A point `v : ι → ℤ` far from the origin has a large gap between its values. If the function is
unchanged when everything above the gap is moved, one third difference vanishes there.
-/

namespace Gaps
open PowerSeries

variable {ι : Type*} {s : (ι → ℤ) → ℤ} {φ ψ : (ι → ℤ) → ℤ}

/-! ### Gaps -/

/-- Some value is at most `a`, some value is above `a + G`, and none lies in between. -/
def GapAt (G : ℕ) (a : ℤ) (v : ι → ℤ) : Prop :=
  (∀ u, v u ≤ a ∨ a + G < v u) ∧ (∃ u, v u ≤ a) ∧ ∃ u, a + G < v u

/-- A function that is `0` somewhere and has no gap is bounded. -/
theorem bounded_of_no_gap [Fintype ι] {G : ℕ} {v : ι → ℤ} {o : ι} (ho : v o = 0)
    (h : ∀ a, ¬ GapAt G a v) (u : ι) : |v u| ≤ (G + 1) * Fintype.card ι := by
  classical
  -- one sign at a time
  have key : ∀ w : ι → ℤ, w o = 0 → (∀ a : ℤ, 0 ≤ a → (∃ u, a + G < w u) →
      ∃ u, a < w u ∧ w u ≤ a + G) → ∀ u, w u ≤ (G + 1) * Fintype.card ι := by
    intro w hw hg u
    by_contra hc
    push Not at hc
    have : ∀ i : Fin (Fintype.card ι), ∃ x, (i : ℤ) * (G + 1) < w x ∧ w x ≤ i * (G + 1) + G := by
      intro i
      refine hg _ (by positivity) ⟨u, lt_of_le_of_lt ?_ hc⟩
      have h1 : (i : ℤ) + 1 ≤ Fintype.card ι := by have := i.2; omega
      nlinarith
    choose f hf using this
    have hinj : Function.Injective fun i : Option (Fin (Fintype.card ι)) => i.elim o f := by
      have ne : ∀ i, f i ≠ o := fun i e => by
        have := (hf i).1; rw [e, hw] at this
        have : (0 : ℤ) ≤ i * (G + 1) := by positivity
        omega
      rintro (_ | i) (_ | j) e
      · rfl
      · exact absurd e.symm (ne j)
      · exact absurd e (ne i)
      · simp only [Option.elim] at e
        have hi := hf i; have hj := hf j
        rw [e] at hi
        congr 1; apply Fin.ext
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have : (i : ℤ) + 1 ≤ j := by omega
          nlinarith
        · have : (j : ℤ) + 1 ≤ i := by omega
          nlinarith
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [abs_le]
  constructor
  · have := key (fun u => -v u) (by simp [ho]) (fun a ha ⟨u, hu⟩ => ?_) u
    · linarith
    · by_contra hc
      push Not at hc
      refine h (-a - G - 1) ⟨fun x => ?_, ⟨u, by omega⟩, ⟨o, by omega⟩⟩
      have := hc x
      by_cases hx : a < -v x
      · left; have := this hx; omega
      · right; omega
  · refine key v ho (fun a ha hu => ?_) u
    by_contra hc
    push Not at hc
    exact h a ⟨fun x => (le_or_gt (v x) a).imp_right (hc x), ⟨o, by omega⟩, hu⟩

/-- **The finite-support lemma.** If at every point with a large enough gap one of the third
differences vanishes nearby, the series is a polynomial divided by the factors of the rays. -/
theorem Sr_rational [Fintype ι] {d : (ι → ℤ) → ℕ} {L : List (ι → ℤ)} {o : ι}
    (hd : ∀ ρ ∈ L, ∀ v, s (v + ρ) = s v + d ρ) (hL : ∀ ρ ∈ L, ∀ u, |ρ u| ≤ 1)
    (hLo : ∀ ρ ∈ L, ρ o = 0) (h : Sup s φ) (ho : ∀ v, φ v ≠ 0 → v o = 0) {G : ℕ}
    (hG : ∀ v a, GapAt G a v →
      (∃ ρ ∈ L, ∀ w, (∀ u, |w u - v u| ≤ 3 * L.length) → D3 ρ φ w = 0) ∨
      ∀ w, (∀ u, |w u - v u| ≤ 3 * L.length) → φ w = 0) :
    ∃ P : Polynomial ℤ, (L.map fun ρ => (1 - X ^ d ρ : ℤ⟦X⟧) ^ 3).prod * Sr s φ = P := by
  classical
  obtain ⟨h1, h2⟩ := Sr_ops hd h
  rw [← h2]
  refine Sr_poly h1 ?_
  have ho' : ∀ v, ops L φ v ≠ 0 → v o = 0 := by
    clear h2 h1 hG hd
    induction L with
    | nil => exact ho
    | cons ρ L ih =>
      intro v hv
      have ih := ih (fun σ hσ => hL σ (by simp [hσ])) fun σ hσ => hLo σ (by simp [hσ])
      have hρ := hLo ρ (by simp)
      by_contra hc
      apply hv
      change D3 ρ (ops L φ) v = 0
      have z : ∀ w : ι → ℤ, w o = v o → ops L φ w = 0 := fun w hw => by
        by_contra h; exact hc (hw ▸ ih w h)
      have hs : ∀ w : ι → ℤ, (w - ρ) o = w o := fun w => by rw [Pi.sub_apply, hρ, sub_zero]
      rw [D3_apply, z v rfl, z _ (hs v), z _ ((hs _).trans (hs v)),
        z _ (((hs _).trans (hs _)).trans (hs v))]; rfl
  have hfin : (Set.pi Set.univ fun _ : ι =>
      Set.Icc (-(((G : ℤ) + 1) * Fintype.card ι)) (((G : ℤ) + 1) * Fintype.card ι)).Finite :=
    Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hfin.subset fun v hv => ?_
  have hb : ∀ a, ¬ GapAt G a v := by
    intro a ha
    apply hv
    rcases hG v a ha with ⟨ρ, hρ, hz⟩ | hz
    · rw [ops_erase hρ]
      refine ops_zero (fun σ hσ => hL σ (List.mem_of_mem_erase hσ)) fun w hw => hz w fun u =>
        (hw u).trans ?_
      have := List.length_erase_of_mem hρ
      have : (L.erase ρ).length ≤ L.length := by omega
      exact_mod_cast Nat.mul_le_mul_left 3 this
    · exact ops_zero hL hz
  exact Set.mem_univ_pi.2 fun u => abs_le.1 (bounded_of_no_gap (ho' v hv) hb u)

end Gaps
