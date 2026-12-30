import Gaps.Series

/-!
# Values of rational power series at a complex number

`Val z f c`: the power series `f` is a quotient `P / q` of polynomials with `q(z) ≠ 0`, and
`P(z) / q(z) = c`.
-/

namespace Gaps
open PowerSeries

/-- `f` is rational without pole at `z`, with value `c`. -/
def Val (z : ℂ) (f : ℤ⟦X⟧) (c : ℂ) : Prop :=
  ∃ q P : Polynomial ℤ, Polynomial.aeval z q ≠ 0 ∧ f * (q : ℤ⟦X⟧) = P ∧
    Polynomial.aeval z P = c * Polynomial.aeval z q

/-- `f` is rational without pole at `z`. -/
def Rg (z : ℂ) (f : ℤ⟦X⟧) : Prop := ∃ c, Val z f c

namespace Val
variable {z : ℂ} {f g : ℤ⟦X⟧} {c d : ℂ}

theorem poly (P : Polynomial ℤ) : Val z (P : ℤ⟦X⟧) (Polynomial.aeval z P) :=
  ⟨1, P, by simp, by simp, by simp⟩
theorem zero : Val z 0 0 := by simpa using poly (z := z) 0
theorem one : Val z 1 1 := by simpa using poly (z := z) 1
theorem const (n : ℤ) : Val z (C n) n := by
  have := poly (z := z) (Polynomial.C n)
  have e : algebraMap ℤ ℂ n = n := by simp
  rwa [Polynomial.coe_C, Polynomial.aeval_C, e] at this
theorem X_pow (n : ℕ) : Val z (X ^ n) (z ^ n) := by simpa using poly (z := z) (Polynomial.X ^ n)

theorem add (h : Val z f c) (h' : Val z g d) : Val z (f + g) (c + d) := by
  obtain ⟨q, P, h1, h2, h3⟩ := h; obtain ⟨q', P', h1', h2', h3'⟩ := h'
  refine ⟨q * q', P * q' + P' * q, by simp [h1, h1'], ?_, ?_⟩
  · push_cast; rw [← h2, ← h2']; ring
  · simp only [map_add, map_mul, h3, h3']; ring

theorem mul (h : Val z f c) (h' : Val z g d) : Val z (f * g) (c * d) := by
  obtain ⟨q, P, h1, h2, h3⟩ := h; obtain ⟨q', P', h1', h2', h3'⟩ := h'
  refine ⟨q * q', P * P', by simp [h1, h1'], ?_, ?_⟩
  · push_cast; rw [← h2, ← h2']; ring
  · simp only [map_mul, h3, h3']; ring

theorem neg (h : Val z f c) : Val z (-f) (-c) := by
  have := (const (z := z) (-1)).mul h; simpa using this
theorem sub (h : Val z f c) (h' : Val z g d) : Val z (f - g) (c - d) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem pow (h : Val z f c) (n : ℕ) : Val z (f ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℤ⟦X⟧} {c : ι → ℂ} (h : ∀ i ∈ s, Val z (F i) (c i)) :
    Val z (∑ i ∈ s, F i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem prod {ι : Type*} (s : Finset ι) {F : ι → ℤ⟦X⟧} {c : ι → ℂ}
    (h : ∀ i ∈ s, Val z (F i) (c i)) : Val z (∏ i ∈ s, F i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))

theorem unique (h : Val z f c) (h' : Val z f d) : c = d := by
  obtain ⟨q, P, h1, h2, h3⟩ := h; obtain ⟨q', P', h1', h2', h3'⟩ := h'
  have e : (P * q' : Polynomial ℤ) = P' * q := by
    apply Polynomial.coe_injective
    push_cast; rw [← h2, ← h2']; ring
  have := congrArg (Polynomial.aeval z) e
  simp only [map_mul, h3, h3'] at this
  have h0 : (c - d) * (Polynomial.aeval z q * Polynomial.aeval z q') = 0 := by linear_combination this
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (mul_ne_zero h1 h1'))

/-- Divide by a factor that does not vanish at `z`. -/
theorem div (h : Val z (g * f) c) (hg : Val z g d) (hd : d ≠ 0) : Val z f (c / d) := by
  obtain ⟨q, P, h1, h2, h3⟩ := h; obtain ⟨q', P', h1', h2', h3'⟩ := hg
  refine ⟨P' * q, P * q', by simp [h1, h1', h3', hd], ?_, ?_⟩
  · push_cast; rw [← h2, ← h2']; ring
  · simp only [map_mul, h3, h3']; field_simp

theorem one_sub (n : ℕ) : Val z (1 - X ^ n) (1 - z ^ n) := one.sub (X_pow n)

theorem rg (h : Val z f c) : Rg z f := ⟨c, h⟩
end Val

namespace Rg
variable {z : ℂ} {f g : ℤ⟦X⟧}
theorem add (h : Rg z f) (h' : Rg z g) : Rg z (f + g) := by
  obtain ⟨c, h⟩ := h; obtain ⟨d, h'⟩ := h'; exact ⟨_, h.add h'⟩
theorem sub (h : Rg z f) (h' : Rg z g) : Rg z (f - g) := by
  obtain ⟨c, h⟩ := h; obtain ⟨d, h'⟩ := h'; exact ⟨_, h.sub h'⟩
theorem mul (h : Rg z f) (h' : Rg z g) : Rg z (f * g) := by
  obtain ⟨c, h⟩ := h; obtain ⟨d, h'⟩ := h'; exact ⟨_, h.mul h'⟩
theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℤ⟦X⟧} (h : ∀ i ∈ s, Rg z (F i)) :
    Rg z (∑ i ∈ s, F i) := by
  classical
  choose! c hc using h
  exact ⟨_, Val.sum s hc⟩
theorem const (n : ℤ) : Rg z (C n) := (Val.const n).rg

/-- A polynomial divided by a product of factors `1 - x^d` without zero at `z`. -/
theorem of_prod {ι : Type*} (s : Finset ι) {d : ι → ℕ} (hd : ∀ i ∈ s, z ^ d i ≠ 1)
    (h : ∃ P : Polynomial ℤ, (∏ i ∈ s, (1 - X ^ d i : ℤ⟦X⟧) ^ 3) * f = P) : Rg z f := by
  obtain ⟨P, hP⟩ := h
  have h1 := Val.prod (z := z) s (F := fun i => (1 - X ^ d i : ℤ⟦X⟧) ^ 3)
    (c := fun i => (1 - z ^ d i) ^ 3) fun i _ => (Val.one_sub (d i)).pow 3
  refine ⟨_, Val.div (hP ▸ Val.poly P) h1 (Finset.prod_ne_zero_iff.2 fun i hi => ?_)⟩
  exact pow_ne_zero _ (sub_ne_zero.2 (hd i hi).symm)

/-- A factor that vanishes at `z` kills a regular series. -/
theorem kill (h : Rg z f) {g : ℤ⟦X⟧} (hg : Val z g 0) : Val z (g * f) 0 := by
  obtain ⟨c, h⟩ := h; simpa using hg.mul h
end Rg

end Gaps
