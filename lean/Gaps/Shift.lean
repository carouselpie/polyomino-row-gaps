import Gaps.Series

/-!
# Shift operators

`Sr s φ = Σ_v φ(v) x^(s v)` for a function `φ` on `ι → ℤ`. Replacing `φ` by `φ - φ(· - ρ)`
multiplies the series by `1 - x^(s ρ)`. If enough shifts turn `φ` into a function of finite
support, the series is a polynomial divided by the product of these factors.
-/

namespace Gaps
open PowerSeries

variable {ι : Type*}

/-- `φ` lives on nonnegative sizes and has finitely many nonzero values of each size. -/
def Sup (s : (ι → ℤ) → ℤ) (φ : (ι → ℤ) → ℤ) : Prop :=
  (∀ v, φ v ≠ 0 → 0 ≤ s v) ∧ ∀ n : ℕ, {v | φ v ≠ 0 ∧ s v = n}.Finite

/-- `Σ_v φ(v) x^(s v)`. -/
noncomputable def Sr (s : (ι → ℤ) → ℤ) (φ : (ι → ℤ) → ℤ) : ℤ⟦X⟧ :=
  mk fun n => ∑ᶠ v ∈ {v | φ v ≠ 0 ∧ s v = (n : ℤ)}, φ v

variable {s : (ι → ℤ) → ℤ} {φ ψ : (ι → ℤ) → ℤ}

theorem coeff_Sr (n : ℕ) {F : Finset (ι → ℤ)} (hF : ∀ v, φ v ≠ 0 → s v = n → v ∈ F) :
    coeff n (Sr s φ) = ∑ v ∈ F, if s v = n then φ v else 0 := by
  classical
  rw [Sr, coeff_mk, finsum_mem_eq_sum_of_inter_support_eq (t := F.filter fun v => s v = n)]
  · rw [Finset.sum_filter]
  · ext v
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.coe_filter]
    exact ⟨fun h => ⟨⟨hF v h.2 h.1.2, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.2, h.1.2⟩, h.2⟩⟩

theorem Sup.finset (h : Sup s φ) (n : ℕ) : ∃ F : Finset (ι → ℤ), ∀ v, φ v ≠ 0 → s v = n → v ∈ F :=
  ⟨(h.2 n).toFinset, fun _ h1 h2 => (h.2 n).mem_toFinset.2 ⟨h1, h2⟩⟩

theorem Sup.of_imp (h : Sup s φ) (hi : ∀ v, ψ v ≠ 0 → φ v ≠ 0) : Sup s ψ :=
  ⟨fun v hv => h.1 v (hi v hv), fun n => (h.2 n).subset fun v hv => ⟨hi v hv.1, hv.2⟩⟩

theorem Sup.add (h : Sup s φ) (h' : Sup s ψ) : Sup s (fun v => φ v + ψ v) := by
  have key : ∀ v, φ v + ψ v ≠ 0 → φ v ≠ 0 ∨ ψ v ≠ 0 := fun v hv => by
    by_contra hc; push Not at hc; exact hv (by rw [hc.1, hc.2]; rfl)
  refine ⟨fun v hv => (key v hv).elim (h.1 v) (h'.1 v), fun n =>
    ((h.2 n).union (h'.2 n)).subset fun v hv => ?_⟩
  exact (key v hv.1).imp (fun h => ⟨h, hv.2⟩) fun h => ⟨h, hv.2⟩

theorem Sup.neg (h : Sup s φ) : Sup s (fun v => -φ v) := h.of_imp fun v hv => by simpa using hv

theorem Sup.sub (h : Sup s φ) (h' : Sup s ψ) : Sup s (fun v => φ v - ψ v) := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem Sr_add (h : Sup s φ) (h' : Sup s ψ) : Sr s (fun v => φ v + ψ v) = Sr s φ + Sr s ψ := by
  classical
  ext n
  obtain ⟨F, hF⟩ := h.finset n; obtain ⟨F', hF'⟩ := h'.finset n; obtain ⟨F'', hF''⟩ := (h.add h').finset n
  rw [map_add, coeff_Sr n (φ := φ) (F := F ∪ F' ∪ F'') fun v a b => by simp [hF v a b],
    coeff_Sr n (φ := ψ) (F := F ∪ F' ∪ F'') fun v a b => by simp [hF' v a b],
    coeff_Sr n (F := F ∪ F' ∪ F'') fun v a b => Finset.mem_union_right _ (hF'' v a b),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

theorem Sr_mul (c : ℤ) (h : Sup s φ) : Sr s (fun v => c * φ v) = C c * Sr s φ := by
  ext n
  obtain ⟨F, hF⟩ := h.finset n
  rw [coeff_C_mul, coeff_Sr n hF, coeff_Sr n (F := F) fun v a b => hF v (right_ne_zero_of_mul a) b,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp

theorem Sr_sub (h : Sup s φ) (h' : Sup s ψ) : Sr s (fun v => φ v - ψ v) = Sr s φ - Sr s ψ := by
  have := Sr_add h h'.neg
  have e : Sr s (fun v => -ψ v) = - Sr s ψ := by
    have := Sr_mul (-1) h'
    simpa using this
  rw [e] at this
  simpa [sub_eq_add_neg] using this

theorem Sup.shift (h : Sup s φ) {ρ : ι → ℤ} {d : ℕ} (hd : ∀ v, s (v + ρ) = s v + d) :
    Sup s (fun v => φ (v - ρ)) := by
  have e : ∀ v, s v = s (v - ρ) + d := fun v => by rw [← hd, sub_add_cancel]
  refine ⟨fun v hv => by have := h.1 _ hv; rw [e]; omega, fun n => ?_⟩
  by_cases hn : d ≤ n
  · refine ((h.2 (n - d)).image fun v => v + ρ).subset fun v hv => ⟨v - ρ, ⟨hv.1, ?_⟩, by simp⟩
    have := e v; have := hv.2; omega
  · refine Set.finite_empty.subset fun v hv => ?_
    have := h.1 _ hv.1; have := e v; have := hv.2; omega

theorem Sr_shift (h : Sup s φ) {ρ : ι → ℤ} {d : ℕ} (hd : ∀ v, s (v + ρ) = s v + d) :
    Sr s (fun v => φ (v - ρ)) = X ^ d * Sr s φ := by
  classical
  have e : ∀ v, s v = s (v - ρ) + d := fun v => by rw [← hd, sub_add_cancel]
  ext n
  rw [coeff_X_pow_mul']
  obtain ⟨F', hF'⟩ := (h.shift hd).finset n
  split_ifs with hn
  · obtain ⟨F, hF⟩ := h.finset (n - d)
    rw [coeff_Sr (n - d) hF, coeff_Sr n (F := F.image fun v => v + ρ) fun v a b =>
      Finset.mem_image.2 ⟨v - ρ, hF _ a (by have := e v; omega), by simp⟩,
      Finset.sum_image fun a _ b _ h => add_right_cancel h]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [add_sub_cancel_right, hd]
    refine if_congr ?_ rfl rfl
    omega
  · rw [coeff_Sr n hF']
    refine Finset.sum_eq_zero fun v _ => ?_
    split_ifs with hs
    · by_contra hc
      have := h.1 _ hc; have := e v; omega
    · rfl

/-- Finite support gives a polynomial. -/
theorem Sr_poly (h : Sup s φ) (hf : {v | φ v ≠ 0}.Finite) : ∃ P : Polynomial ℤ, Sr s φ = P := by
  classical
  refine ⟨∑ v ∈ hf.toFinset, Polynomial.C (φ v) * Polynomial.X ^ (s v).toNat, ?_⟩
  ext n
  rw [coeff_Sr n (F := hf.toFinset) fun v a _ => by simpa using a, Polynomial.coeff_coe,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun v hv => ?_
  have := h.1 v (by simpa using hv)
  rw [Polynomial.coeff_C_mul_X_pow]
  exact if_congr (by omega) rfl rfl

/-! ### Difference operators -/

/-- `φ - φ(· - ρ)`. -/
def Dl (ρ : ι → ℤ) (φ : (ι → ℤ) → ℤ) : (ι → ℤ) → ℤ := fun v => φ v - φ (v - ρ)

theorem Dl_comm (ρ σ : ι → ℤ) (φ : (ι → ℤ) → ℤ) : Dl ρ (Dl σ φ) = Dl σ (Dl ρ φ) := by
  funext v; simp only [Dl, sub_right_comm v ρ σ]; ring

/-- The third difference. -/
def D3 (ρ : ι → ℤ) (φ : (ι → ℤ) → ℤ) := Dl ρ (Dl ρ (Dl ρ φ))

theorem D3_apply (ρ : ι → ℤ) (φ : (ι → ℤ) → ℤ) (v : ι → ℤ) :
    D3 ρ φ v = φ v - 3 * φ (v - ρ) + 3 * φ (v - ρ - ρ) - φ (v - ρ - ρ - ρ) := by
  simp only [D3, Dl]; ring

theorem D3_comm (ρ σ : ι → ℤ) (φ : (ι → ℤ) → ℤ) : D3 ρ (D3 σ φ) = D3 σ (D3 ρ φ) := by
  simp only [D3, Dl_comm ρ σ]

theorem Sup.Dl (h : Sup s φ) {ρ : ι → ℤ} {d : ℕ} (hd : ∀ v, s (v + ρ) = s v + d) :
    Sup s (Dl ρ φ) := h.sub (h.shift hd)

theorem Sr_Dl (h : Sup s φ) {ρ : ι → ℤ} {d : ℕ} (hd : ∀ v, s (v + ρ) = s v + d) :
    Sr s (Gaps.Dl ρ φ) = (1 - X ^ d) * Sr s φ := by
  unfold Gaps.Dl; rw [Sr_sub h (h.shift hd), Sr_shift h hd]; ring

theorem Sup.D3 (h : Sup s φ) {ρ : ι → ℤ} {d : ℕ} (hd : ∀ v, s (v + ρ) = s v + d) :
    Sup s (D3 ρ φ) := ((h.Dl hd).Dl hd).Dl hd

theorem Sr_D3 (h : Sup s φ) {ρ : ι → ℤ} {d : ℕ} (hd : ∀ v, s (v + ρ) = s v + d) :
    Sr s (Gaps.D3 ρ φ) = (1 - X ^ d) ^ 3 * Sr s φ := by
  unfold Gaps.D3; rw [Sr_Dl ((h.Dl hd).Dl hd) hd, Sr_Dl (h.Dl hd) hd, Sr_Dl h hd]; ring

/-- Apply the third differences along a list of rays. -/
def ops (L : List (ι → ℤ)) (φ : (ι → ℤ) → ℤ) : (ι → ℤ) → ℤ := L.foldr D3 φ

theorem ops_erase [DecidableEq (ι → ℤ)] {L : List (ι → ℤ)} {ρ : ι → ℤ} (h : ρ ∈ L)
    (φ : (ι → ℤ) → ℤ) : ops L φ = ops (L.erase ρ) (D3 ρ φ) := by
  induction L with
  | nil => simp at h
  | cons σ L ih =>
    by_cases e : σ = ρ
    · subst e
      rw [List.erase_cons_head]
      clear ih h
      induction L with
      | nil => rfl
      | cons τ L ih =>
        change D3 σ (D3 τ (ops L φ)) = D3 τ (ops L (D3 σ φ))
        rw [D3_comm]; exact congrArg _ ih
    · rw [List.erase_cons_tail (by simpa using e)]
      have h : ρ ∈ L := (List.mem_cons.1 h).resolve_left fun h => e h.symm
      exact congrArg (D3 σ) (ih h)

theorem D3_zero {ρ : ι → ℤ} (hρ : ∀ u, |ρ u| ≤ 1) {v : ι → ℤ}
    (h : ∀ w : ι → ℤ, (∀ u, |w u - v u| ≤ 3) → φ w = 0) : D3 ρ φ v = 0 := by
  have h1 : ∀ u, -1 ≤ ρ u ∧ ρ u ≤ 1 := fun u => abs_le.1 (hρ u)
  have e0 : φ v = 0 := h _ fun u => by simp
  have e1 : φ (v - ρ) = 0 := h _ fun u => by
    have := h1 u; rw [Pi.sub_apply, abs_le]; omega
  have e2 : φ (v - ρ - ρ) = 0 := h _ fun u => by
    have := h1 u; rw [Pi.sub_apply, Pi.sub_apply, abs_le]; omega
  have e3 : φ (v - ρ - ρ - ρ) = 0 := h _ fun u => by
    have := h1 u; rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, abs_le]; omega
  rw [D3_apply, e0, e1, e2, e3]; rfl

/-- `ops` only looks at nearby points. -/
theorem ops_zero {L : List (ι → ℤ)} (hL : ∀ ρ ∈ L, ∀ u, |ρ u| ≤ 1) {v : ι → ℤ}
    (h : ∀ w : ι → ℤ, (∀ u, |w u - v u| ≤ 3 * L.length) → φ w = 0) : ops L φ v = 0 := by
  induction L generalizing v with
  | nil => exact h v fun u => by simp
  | cons ρ L ih =>
    refine D3_zero (φ := ops L φ) (hL ρ List.mem_cons_self) fun w hw =>
      ih (fun σ hσ => hL σ (List.mem_cons_of_mem _ hσ)) fun z hz => h z fun u => ?_
    have h1 := abs_le.1 (hw u); have h2 := abs_le.1 (hz u)
    rw [List.length_cons, abs_le]; push_cast; omega

theorem Sr_ops {d : (ι → ℤ) → ℕ} {L : List (ι → ℤ)}
    (hd : ∀ ρ ∈ L, ∀ v, s (v + ρ) = s v + d ρ) (h : Sup s φ) :
    Sup s (ops L φ) ∧ Sr s (ops L φ) = (L.map fun ρ => (1 - X ^ d ρ : ℤ⟦X⟧) ^ 3).prod * Sr s φ := by
  induction L with
  | nil => exact ⟨h, by simp [ops]⟩
  | cons ρ L ih =>
    obtain ⟨h1, h2⟩ := ih fun σ hσ => hd σ (by simp [hσ])
    have h3 := hd ρ (by simp)
    refine ⟨h1.D3 h3, ?_⟩
    change Sr s (D3 ρ (ops L φ)) = _
    rw [Sr_D3 h1 h3, h2, List.map_cons, List.prod_cons]; ring

end Gaps
