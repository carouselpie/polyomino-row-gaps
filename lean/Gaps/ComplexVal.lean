import Gaps.Nonzero
import Gaps.Polyomino

/-! # Values of series with complex coefficients, and the series over all `k` -/

namespace Gaps
open PowerSeries

/-- As `Val`, with complex coefficients. -/
def VC (z : ℂ) (f : ℂ⟦X⟧) (c : ℂ) : Prop :=
  ∃ q P : Polynomial ℂ, q.eval z ≠ 0 ∧ f * (q : ℂ⟦X⟧) = P ∧ P.eval z = c * q.eval z

namespace VC
variable {z : ℂ} {f g : ℂ⟦X⟧} {c d : ℂ}

theorem poly (P : Polynomial ℂ) : VC z (P : ℂ⟦X⟧) (P.eval z) := ⟨1, P, by simp, by simp, by simp⟩
theorem zero : VC z 0 0 := by simpa using poly (z := z) 0
theorem nat (n : ℕ) : VC z (n : ℂ⟦X⟧) n := by
  have := poly (z := z) (Polynomial.C (n : ℂ))
  rw [Polynomial.coe_C, Polynomial.eval_C] at this
  simpa using this

theorem add (h : VC z f c) (h' : VC z g d) : VC z (f + g) (c + d) := by
  obtain ⟨q, P, h1, h2, h3⟩ := h; obtain ⟨q', P', h1', h2', h3'⟩ := h'
  refine ⟨q * q', P * q' + P' * q, by simp [h1, h1'], ?_, ?_⟩
  · push_cast; rw [← h2, ← h2']; ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, h3, h3']; ring
theorem mul (h : VC z f c) (h' : VC z g d) : VC z (f * g) (c * d) := by
  obtain ⟨q, P, h1, h2, h3⟩ := h; obtain ⟨q', P', h1', h2', h3'⟩ := h'
  refine ⟨q * q', P * P', by simp [h1, h1'], ?_, ?_⟩
  · push_cast; rw [← h2, ← h2']; ring
  · simp only [Polynomial.eval_mul, h3, h3']; ring
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℂ⟦X⟧} {c : ι → ℂ} (h : ∀ i ∈ s, VC z (F i) (c i)) :
    VC z (∑ i ∈ s, F i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))
theorem unique (h : VC z f c) (h' : VC z f d) : c = d := by
  obtain ⟨q, P, h1, h2, h3⟩ := h; obtain ⟨q', P', h1', h2', h3'⟩ := h'
  have e : P * q' = P' * q := by
    apply Polynomial.coe_injective
    push_cast; rw [← h2, ← h2']; ring
  have := congrArg (Polynomial.eval z) e
  simp only [Polynomial.eval_mul, h3, h3'] at this
  have h0 : (c - d) * (q.eval z * q'.eval z) = 0 := by linear_combination this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (mul_ne_zero h1 h1'))

theorem of_val {f : ℤ⟦X⟧} (h : Val z f c) : VC z (f.map (Int.castRingHom ℂ)) c := by
  obtain ⟨q, P, h1, h2, h3⟩ := h
  have e : ∀ p : Polynomial ℤ, (p.map (Int.castRingHom ℂ)).eval z = Polynomial.aeval z p := fun p => by
    rw [Polynomial.eval_map, Polynomial.aeval_def]; rfl
  refine ⟨q.map (Int.castRingHom ℂ), P.map (Int.castRingHom ℂ), by rwa [e], ?_, by rw [e, e, h3]⟩
  rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul, h2]
end VC

/-- `Σ count k n · x^n y^k`. -/
noncomputable def GG : ℂ⟦X⟧⟦X⟧ := mk fun k => mk fun n => (count k n : ℂ)

theorem coeff_GG (k : ℕ) : coeff k GG = (Lk k).map (Int.castRingHom ℂ) := by
  rw [GG, coeff_mk]
  ext n
  rw [coeff_mk, coeff_map, ← count_eq]; simp

theorem primes_infinite (B : ℕ) : {k : ℕ | (k + 1).Prime ∧ B < k}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun n => ?_
  obtain ⟨p, h1, h2⟩ := Nat.exists_infinite_primes (max n B + 2)
  have := le_max_left n B; have := le_max_right n B
  exact ⟨p - 1, ⟨by rwa [show p - 1 + 1 = p by omega], by omega⟩, by omega⟩

section
variable {z c c' : ℂ} {W F : ℂ⟦X⟧}
theorem term_val (q : Polynomial ℂ) (n : ℕ) (h : VC z (W * F) c) :
    VC z (W * ((q : ℂ⟦X⟧) * ((n : ℂ⟦X⟧) * F))) (c * (q * Polynomial.C (n : ℂ)).eval z) := by
  have h1 := (VC.poly (z := z) q).mul ((VC.nat (z := z) n).mul h)
  have e1 : W * ((q : ℂ⟦X⟧) * ((n : ℂ⟦X⟧) * F)) = (q : ℂ⟦X⟧) * ((n : ℂ⟦X⟧) * (W * F)) := by ring
  have e2 : c * (q * Polynomial.C (n : ℂ)).eval z = q.eval z * ((n : ℂ) * c) := by
    rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
  rw [e1, e2]; exact h1
theorem term_zero (q : Polynomial ℂ) (n : ℕ) (hW : VC z W 0) (hF : VC z F c') :
    VC z (W * ((q : ℂ⟦X⟧) * ((n : ℂ⟦X⟧) * F))) 0 := by
  have h1 := hW.mul ((VC.poly (z := z) q).mul ((VC.nat (z := z) n).mul hF))
  rwa [zero_mul] at h1
end

end Gaps
