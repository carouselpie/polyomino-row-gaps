import Mathlib

/-!
# Counting series

`GF s f = Σ_a f(a) x^(s a)` for a size function `s` with finite fibres, and the class `Adm R N`
of power series whose denominator divides `D^N · Π_{m ≤ R} (1 - x^m)^e` for some `e`.
-/

namespace Gaps
open PowerSeries

/-! ### Weighted counting -/

section GF
variable {α β : Type*}

/-- There are finitely many objects of each size. -/
def Graded (s : α → ℕ) : Prop := ∀ n, {a | s a = n}.Finite

open Classical in
/-- The objects of size `n`. -/
noncomputable def fib (s : α → ℕ) (n : ℕ) : Finset α :=
  if h : {a | s a = n}.Finite then h.toFinset else ∅

theorem mem_fib {s : α → ℕ} (h : Graded s) {n : ℕ} {a : α} : a ∈ fib s n ↔ s a = n := by
  simp [fib, h n]

/-- `Σ_a f(a) x^(s a)`. -/
noncomputable def GF (s : α → ℕ) (f : α → ℤ) : ℤ⟦X⟧ := mk fun n => ∑ a ∈ fib s n, f a

theorem coeff_GF (s : α → ℕ) (f : α → ℤ) (n : ℕ) : coeff n (GF s f) = ∑ a ∈ fib s n, f a := by
  simp [GF]

theorem GF_add (s : α → ℕ) (f g : α → ℤ) : GF s (fun a => f a + g a) = GF s f + GF s g := by
  ext n; simp [coeff_GF, Finset.sum_add_distrib]

theorem GF_sub (s : α → ℕ) (f g : α → ℤ) : GF s (fun a => f a - g a) = GF s f - GF s g := by
  ext n; simp [coeff_GF, Finset.sum_sub_distrib]

theorem GF_const_mul (s : α → ℕ) (c : ℤ) (f : α → ℤ) :
    GF s (fun a => c * f a) = C c * GF s f := by
  ext n; simp [coeff_GF, Finset.mul_sum]

theorem Graded.comp_injective {s : α → ℕ} (h : Graded s) {e : β → α} (he : Function.Injective e) :
    Graded (fun b => s (e b)) := fun n => (h n).preimage he.injOn

theorem GF_equiv {s : α → ℕ} {t : β → ℕ} (hs : Graded s) (e : α ≃ β) (h : ∀ a, t (e a) = s a)
    {f : α → ℤ} {g : β → ℤ} (hf : ∀ a, g (e a) = f a) : GF s f = GF t g := by
  have ht : Graded t := by
    have := hs.comp_injective e.symm.injective
    intro n; convert this n using 3 with b
    show t b = n ↔ s (e.symm b) = n
    rw [← h, e.apply_symm_apply]
  ext n
  rw [coeff_GF, coeff_GF]
  refine Finset.sum_bij (fun a _ => e a) (fun a ha => ?_) (fun a _ b _ hab => e.injective hab)
    (fun b hb => ⟨e.symm b, ?_, e.apply_symm_apply b⟩) (fun a _ => (hf a).symm)
  · rw [mem_fib ht, h, (mem_fib hs).1 ha]
  · rw [mem_fib hs, ← h, e.apply_symm_apply, (mem_fib ht).1 hb]

theorem GF_shift {s : α → ℕ} (hs : Graded s) (d : ℕ) (f : α → ℤ) :
    GF (fun a => d + s a) f = X ^ d * GF s f := by
  have ht : Graded (fun a => d + s a) := fun n =>
    (hs (n - d)).subset fun a (ha : d + s a = n) => (by omega : s a = n - d)
  ext n
  rw [coeff_X_pow_mul', coeff_GF]
  split_ifs with h
  · rw [coeff_GF]
    refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
    rw [mem_fib ht, mem_fib hs]; omega
  · refine Finset.sum_eq_zero fun a ha => ?_
    rw [mem_fib ht] at ha; omega

theorem Graded.sum {s : α → ℕ} {t : β → ℕ} (hs : Graded s) (ht : Graded t) :
    Graded (Sum.elim s t) := fun n => by
  refine (((hs n).image Sum.inl).union ((ht n).image Sum.inr)).subset ?_
  rintro (a | b) h
  · exact Or.inl ⟨a, h, rfl⟩
  · exact Or.inr ⟨b, h, rfl⟩

theorem GF_sum {s : α → ℕ} {t : β → ℕ} (hs : Graded s) (ht : Graded t) (f : α ⊕ β → ℤ) :
    GF (Sum.elim s t) f = GF s (fun a => f (.inl a)) + GF t (fun b => f (.inr b)) := by
  classical
  ext n
  rw [map_add, coeff_GF, coeff_GF, coeff_GF, ← Finset.sum_disjSum]
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  rw [mem_fib (hs.sum ht)]
  rcases x with a | b
  · simp [mem_fib hs]
  · simp [mem_fib ht]

/-- A finite family of classes. -/
theorem Graded.sigma {ι : Type*} [Finite ι] {γ : ι → Type*} {s : ∀ i, γ i → ℕ}
    (hs : ∀ i, Graded (s i)) : Graded (fun x : Σ i, γ i => s x.1 x.2) := fun n => by
  refine (Set.finite_iUnion fun i => (hs i n).image (Sigma.mk i)).subset ?_
  rintro ⟨i, a⟩ h
  exact Set.mem_iUnion.2 ⟨i, a, h, rfl⟩

theorem GF_sigma {ι : Type*} [Fintype ι] {γ : ι → Type*} {s : ∀ i, γ i → ℕ}
    (hs : ∀ i, Graded (s i)) (f : (Σ i, γ i) → ℤ) :
    GF (fun x : Σ i, γ i => s x.1 x.2) f = ∑ i, GF (s i) (fun a => f ⟨i, a⟩) := by
  classical
  ext n
  rw [map_sum, coeff_GF]
  simp only [coeff_GF]
  rw [Finset.sum_sigma' Finset.univ (fun i => fib (s i) n) (fun i a => f ⟨i, a⟩)] 
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  rw [mem_fib (Graded.sigma hs)]
  simp [mem_fib (hs x.1)]

/-- **The gluing formula.** Objects are pairs `(a, b)` with `b` taken from a class depending on
`a`. If the series of that class is `φ a · H + ψ a · K`, the sum over `a` splits into moments. -/
theorem GF_bind {γ : α → Type*} {s : α → ℕ} (hs : Graded s) {t : ∀ a, γ a → ℕ}
    (ht : ∀ a, Graded (t a)) (f φ ψ : α → ℤ) (H K : ℤ⟦X⟧)
    (hg : ∀ a, GF (t a) (fun _ => 1) = C (φ a) * H + C (ψ a) * K) :
    Graded (fun x : Σ a, γ a => s x.1 + t x.1 x.2) ∧
    GF (fun x : Σ a, γ a => s x.1 + t x.1 x.2) (fun x => f x.1)
      = GF s (fun a => f a * φ a) * H + GF s (fun a => f a * ψ a) * K := by
  classical
  have hG : Graded (fun x : Σ a, γ a => s x.1 + t x.1 x.2) := fun n => by
    have h1 : (⋃ i ∈ Finset.range (n + 1), {a | s a = i}).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => hs i
    have h2 : (⋃ a ∈ (⋃ i ∈ Finset.range (n + 1), {a | s a = i}),
        ⋃ j ∈ Finset.range (n + 1), Sigma.mk a '' {b | t a b = j}).Finite :=
      Set.Finite.biUnion h1 fun a _ =>
        Set.Finite.biUnion (Finset.finite_toSet _) fun j _ => (ht a j).image _
    refine h2.subset ?_
    rintro ⟨a, b⟩ (h : s a + t a b = n)
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_image]
    exact ⟨a, ⟨s a, by omega, rfl⟩, t a b, by omega, b, rfl, rfl⟩
  refine ⟨hG, ?_⟩
  ext n
  have key : ∀ a j, ((fib (t a) j).card : ℤ) = φ a * coeff j H + ψ a * coeff j K := by
    intro a j
    have := congrArg (coeff j) (hg a)
    simpa [coeff_GF] using this
  have hL : fib (fun x : Σ a, γ a => s x.1 + t x.1 x.2) n
      = (Finset.HasAntidiagonal.antidiagonal n).biUnion fun p =>
          (fib s p.1).sigma fun a => fib (t a) p.2 := by
    ext ⟨a, b⟩
    simp only [mem_fib hG, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_sigma,
      mem_fib hs, mem_fib (ht a), Prod.exists]
    constructor
    · intro h; exact ⟨_, _, h, rfl, rfl⟩
    · rintro ⟨_, _, h, rfl, rfl⟩; exact h
  rw [coeff_GF, hL, Finset.sum_biUnion, map_add, coeff_mul, coeff_mul, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_sigma, coeff_GF, coeff_GF, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.sum_const, nsmul_eq_mul, key]
    ring
  · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hp' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_sigma, mem_fib hs, mem_fib (ht a)] at h1 h2
    exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))

theorem GF_unique [Unique α] (s : α → ℕ) (f : α → ℤ) :
    GF s f = C (f default) * X ^ s default := by
  have hs : Graded s := fun n => Set.toFinite _
  ext n
  rw [coeff_GF, coeff_C_mul, coeff_X_pow]
  by_cases h : n = s default
  · subst h
    have : fib s (s default) = {default} := by ext a; simp [mem_fib hs, Unique.eq_default a]
    simp [this]
  · rw [ite_eq_right h, mul_zero]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [mem_fib hs, Unique.eq_default a] at ha; exact absurd ha.symm h

theorem GF_empty [IsEmpty α] (s : α → ℕ) (f : α → ℤ) : GF s f = 0 := by
  ext n; rw [coeff_GF]; simp [Finset.eq_empty_of_isEmpty]

end GF

/-! ### Admissible denominators -/

/-- `D` as a polynomial. -/
noncomputable def Dp : Polynomial ℤ :=
  1 - 5 * Polynomial.X + 7 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3

/-- `Π_{m = 1}^{R} (1 - x^m)`. -/
noncomputable def cyc (R : ℕ) : Polynomial ℤ := ∏ m ∈ Finset.Icc 1 R, (1 - Polynomial.X ^ m)

/-- `f` is a polynomial divided by `D^N` and a power of `Π_{m ≤ R} (1 - x^m)`. -/
def Adm (R N : ℕ) (f : ℤ⟦X⟧) : Prop :=
  ∃ (e : ℕ) (P : Polynomial ℤ), f * ((Dp ^ N * cyc R ^ e : Polynomial ℤ) : ℤ⟦X⟧) = P

namespace Adm
variable {R N N' : ℕ} {f g : ℤ⟦X⟧}

theorem of_poly (P : Polynomial ℤ) : Adm R N (P : ℤ⟦X⟧) :=
  ⟨0, P * Dp ^ N, by simp⟩

theorem zero : Adm R N 0 := by simpa using of_poly (R := R) (N := N) 0
theorem one : Adm R N 1 := by simpa using of_poly (R := R) (N := N) 1
theorem C (c : ℤ) : Adm R N (PowerSeries.C c) := by
  have := of_poly (R := R) (N := N) (Polynomial.C c)
  rwa [Polynomial.coe_C] at this
theorem X_pow (n : ℕ) : Adm R N (X ^ n : ℤ⟦X⟧) := by
  simpa using of_poly (R := R) (N := N) (Polynomial.X ^ n)

theorem add (hf : Adm R N f) (hg : Adm R N g) : Adm R N (f + g) := by
  obtain ⟨e, P, h⟩ := hf
  obtain ⟨e', P', h'⟩ := hg
  refine ⟨e + e', P * cyc R ^ e' + P' * cyc R ^ e, ?_⟩
  push_cast at h h' ⊢
  rw [← h, ← h']; ring

theorem mul (hf : Adm R N f) (hg : Adm R N' g) : Adm R (N + N') (f * g) := by
  obtain ⟨e, P, h⟩ := hf
  obtain ⟨e', P', h'⟩ := hg
  refine ⟨e + e', P * P', ?_⟩
  push_cast at h h' ⊢
  rw [← h, ← h']; ring

theorem mono (h : N ≤ N') (hf : Adm R N f) : Adm R N' f := by
  have := hf.mul (one (R := R) (N := N' - N))
  rwa [mul_one, Nat.add_sub_cancel' h] at this

theorem mul0 (hf : Adm R N f) (hg : Adm R 0 g) : Adm R N (f * g) := by
  have := hf.mul hg
  rwa [Nat.add_zero] at this
theorem neg (hf : Adm R N f) : Adm R N (-f) := by
  have := hf.mul0 (C (-1)); simpa using this
theorem sub (hf : Adm R N f) (hg : Adm R N g) : Adm R N (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℤ⟦X⟧) (h : ∀ i ∈ s, Adm R N (F i)) :
    Adm R N (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem cyc_dvd {R R' : ℕ} (h : R ≤ R') : cyc R ∣ cyc R' :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)

theorem mono_R {R R' : ℕ} (h : R ≤ R') (hf : Adm R N f) : Adm R' N f := by
  obtain ⟨e, P, hP⟩ := hf
  obtain ⟨c, hc⟩ := cyc_dvd h
  refine ⟨e, P * c ^ e, ?_⟩
  rw [hc]; push_cast at hP ⊢; rw [← hP]; ring

/-- Dividing by `1 - x^m`, `1 ≤ m ≤ R`: solving a self-loop. -/
theorem of_loop {m : ℕ} (h1 : 1 ≤ m) (h2 : m ≤ R) (h : Adm R N ((1 - X ^ m) * f)) :
    Adm R N f := by
  obtain ⟨e, P, hP⟩ := h
  obtain ⟨c, hc⟩ : (1 - Polynomial.X ^ m : Polynomial ℤ) ∣ cyc R :=
    Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨h1, h2⟩)
  refine ⟨e + 1, P * c, ?_⟩
  have hc' := congrArg (fun p : Polynomial ℤ => (p : ℤ⟦X⟧)) hc
  push_cast at hP hc' ⊢
  rw [← hP, pow_succ (cyc R : ℤ⟦X⟧)]
  nth_rewrite 2 [hc']
  ring

/-- Dividing by `D`: one more stack. -/
theorem of_D (h : Adm R N ((Dp : ℤ⟦X⟧) * f)) : Adm R (N + 1) f := by
  obtain ⟨e, P, hP⟩ := h
  refine ⟨e, P, ?_⟩
  push_cast at hP ⊢
  rw [← hP]; ring

end Adm
end Gaps
