import Gaps.Tree

/-!
# One shift for each constraint of the trees

`rho x` moves the part of the tree beyond the constraint between `x` and its parent. It changes the
slack of `x` by one and no other slack, and the number of cells by `dd x`.
-/

namespace Gaps
variable {l : List ℕ} (hp : ∀ a ∈ l, 1 ≤ a) (ha : Alt l)

/-- The part that moves outward: the rows above a chain edge, or a single leaf. -/
def inn (x u : Co l) : Prop := if kd x ≤ 1 then S u = S x ∧ u.1.1.1 < x.1.1.1 else u = x
instance (x u : Co l) : Decidable (inn x u) := by unfold inn; infer_instance

def Nn (x : Co l) : Finset (Co l) :=
  Finset.univ.filter fun u => if S x = true then inn x u else ¬ inn x u

theorem mem_Nn (x u : Co l) : u ∈ Nn x ↔ if S x = true then inn x u else ¬ inn x u := by simp [Nn]

def rho (o : Bar l) (x : Co l) : Co l → ℤ := sh (o, false) (Nn x)

/-- The change of the slack of `x` under `rho x`. -/
def eta (x : Co l) : ℤ := if kd x ≤ 1 then 1 else -1

theorem inn_self (x : Co l) : inn x x ↔ ¬ kd x ≤ 1 := by unfold inn; split_ifs with h <;> simp [h]

include ha in
theorem inn_par {x : Co l} (hx : x.1.1.1 ≠ 0) : inn x (par hp x) ↔ kd x ≤ 1 := by
  unfold inn
  split_ifs with h
  · rw [par_S hp ha, par_row, rp, ite_eq_left h]; simp only [true_and]; constructor
    · intro _; exact h
    · intro _; omega
  · refine ⟨fun e => absurd (e ▸ par_kd hp ha x) h, fun e => absurd e h⟩

include ha in
theorem inn_other {x x' : Co l} (_hx' : x'.1.1.1 ≠ 0) (hne : x' ≠ x) :
    inn x x' ↔ inn x (par hp x') := by
  unfold inn
  split_ifs with h
  · rw [par_S hp ha, par_row, rp]
    split_ifs with h'
    · refine and_congr_right fun hs => ⟨fun _ => by omega, fun h1 => ?_⟩
      by_contra h2
      have hr : x'.1.1.1 = x.1.1.1 := by omega
      apply hne
      rw [eq_hub hp ha h, eq_hub hp ha h']
      simp only [hs, hr]
    · rfl
  · refine ⟨fun e => absurd e hne, fun e => absurd (e ▸ par_kd hp ha x') h⟩

theorem rho_sub (o : Bar l) (x a b : Co l) : rho o x a - rho o x b =
    (if S x = true then 1 else -1) * ((if inn x a then 1 else 0) - if inn x b then 1 else 0) := by
  unfold rho sh Nn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : S x = true
  · simp only [h, ite_true]; ring
  · simp only [ite_eq_right h]
    by_cases h1 : inn x a <;> by_cases h2 : inn x b <;> simp only [h1, h2, not_true, not_false_iff, ite_true, ite_false] <;> ring

theorem L_sub (x : Co l) (v σ : Co l → ℤ) : L hp x (v - σ) =
    L hp x v - (if S x = true then -1 else 1) * (σ x - σ (par hp x)) := by
  unfold L; simp only [Pi.sub_apply]; ring

include ha in
theorem L_self (o : Bar l) {x : Co l} (hx : x.1.1.1 ≠ 0) (v : Co l → ℤ) :
    L hp x (v - rho o x) = L hp x v - eta x := by
  rw [L_sub, rho_sub, eta, if_congr (inn_self x) rfl rfl, if_congr (inn_par hp ha hx) rfl rfl]
  by_cases h : kd x ≤ 1 <;> by_cases h' : S x = true <;> simp [h, h']

include ha in
theorem L_other (o : Bar l) {x x' : Co l} (hx' : x'.1.1.1 ≠ 0) (hne : x' ≠ x) (v : Co l → ℤ) :
    L hp x' (v - rho o x) = L hp x' v := by
  rw [L_sub, rho_sub, if_congr (inn_other hp ha hx' hne) rfl rfl]; ring

/-! ### The change of the size -/

/-- The bar is stretched by the main cut. -/
def cross (B : Bar l) : Prop := S (B, false) = false ∧ S (B, true) = true
instance (B : Bar l) : Decidable (cross B) := by unfold cross; infer_instance

/-- The number of stretched bars above row `r`. -/
def J (l : List ℕ) (r : ℕ) : ℕ := (Finset.univ.filter fun B : Bar l => cross B ∧ B.1.1 < r).card

/-- The change of the size under `rho x`. -/
def dd (x : Co l) : ℕ := if kd x ≤ 1 then J l x.1.1.1 else 1

include ha in
theorem S_mono (B : Bar l) (h : S (B, false) = true) : S (B, true) = true := by
  rw [S_iff ha] at h ⊢
  unfold Mst at *
  by_cases he : B.1.1 % 2 = 0
  · simp [he] at h
  · simp only [he, ite_false, Bool.false_eq_true, false_and, or_false] at h ⊢; exact Or.inl h

include ha in
/-- A leaf that moves is a last column; one that stays is a first column. -/
theorem leaf_end {x : Co l} (h : ¬ kd x ≤ 1) : x.2 = S x := by
  rcases cls4 ha x with ⟨_, _, _, hs, hk⟩ | ⟨_, _, _, _, hs, hk⟩ | ⟨_, _, _, _, hs, hk⟩ | ⟨_, _, _, hs, hk⟩
  · omega
  · by_cases hx : x.2 = true
    · rw [hk, ite_eq_left hx] at h; omega
    · rw [hs]; simpa using hx
  · by_cases hx : x.2 = true
    · rw [hs, hx]
    · rw [hk, ite_eq_right hx] at h; omega
  · exact hs.symm

include ha in
theorem size_rho (o : Bar l) (x : Co l) (v : Co l → ℤ) :
    sizeC (v + rho o x) = sizeC v + dd x := by
  have hu : Up (Finset.univ.image fun B : Bar l => (((B, false), (B, true), 0) : Co l × Co l × ℤ))
      (Nn x) := by
    intro c hc h
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.1 hc
    have hm := S_mono ha B
    rw [mem_Nn] at h ⊢
    unfold inn at h ⊢
    by_cases hk : kd x ≤ 1
    · simp only [ite_eq_left hk] at h ⊢
      by_cases hs : S x = true
      · rw [ite_eq_left hs] at h ⊢; rw [hs] at h ⊢; exact ⟨hm h.1, h.2⟩
      · rw [ite_eq_right hs] at h ⊢
        have hs : S x = false := by simpa using hs
        rw [hs] at h ⊢
        refine fun h' => h ⟨?_, h'.2⟩
        by_contra h2; have := hm (by simpa using h2); rw [h'.1] at this; exact absurd this (by simp)
    · have hl := leaf_end ha hk
      simp only [ite_eq_right hk] at h ⊢
      by_cases hs : S x = true
      · rw [ite_eq_left hs] at h; rw [← h] at hl hs; rw [hs] at hl; exact absurd hl (by simp)
      · rw [ite_eq_right hs]
        intro h'; rw [← h'] at hl hs; exact hs hl.symm
  rw [rho, size_shift (fun B => Finset.mem_image.2 ⟨B, Finset.mem_univ _, rfl⟩) hu]
  congr 2
  unfold dd
  by_cases hk : kd x ≤ 1
  · rw [ite_eq_left hk, J]
    congr 1; ext B
    have hm := S_mono ha B
    simp only [str, Finset.mem_filter, Finset.mem_univ, true_and, mem_Nn, inn, ite_eq_left hk, cross]
    cases S x <;> cases h1 : S (B, false) <;> cases h2 : S (B, true) <;> simp_all
  · rw [ite_eq_right hk, Finset.card_eq_one]
    have hl := leaf_end ha hk
    refine ⟨x.1, ?_⟩
    ext B
    simp only [str, Finset.mem_filter, Finset.mem_univ, true_and, mem_Nn, inn, ite_eq_right hk,
      Finset.mem_singleton]
    obtain ⟨D, b⟩ := x
    have hl : b = S (D, b) := hl
    rw [← hl]
    cases b <;> simp [Prod.ext_iff]

/-! ### The slacks determine the point up to the main shift -/

include ha in
theorem root_eq {x : Co l} (hx : x.1.1.1 = 0) : x = (⟨x.1.1, x.1.2⟩, S x) ∧ x.1.2.1 = 0 := by
  rcases cls4 ha x with ⟨_, h, _, hs, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact ⟨by rw [hs], h⟩
  all_goals omega

include ha in
/-- Two points with the same slacks differ by a constant on each side. -/
theorem slack_det {v w : Co l → ℤ} (h : ∀ x : Co l, x.1.1.1 ≠ 0 → L hp x v = L hp x w)
    {a b : ℤ} (h0 : ∀ x : Co l, x.1.1.1 = 0 → v x = w x + if S x = true then b else a) (x : Co l) :
    v x = w x + if S x = true then b else a := by
  have key : ∀ n, ∀ x : Co l, 2 * x.1.1.1 + (if kd x ≤ 1 then 0 else 1) = n →
      v x = w x + if S x = true then b else a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx
      by_cases h1 : x.1.1.1 = 0
      · exact h0 x h1
      · have h2 := ih (2 * (par hp x).1.1.1 + if kd (par hp x) ≤ 1 then 0 else 1) (by
          rw [ite_eq_left (par_kd hp ha x), par_row, ← hx, rp]; split_ifs <;> omega) _ rfl
        rw [par_S hp ha] at h2
        have h3 := h x h1
        unfold L at h3
        by_cases hs : S x = true
        · rw [ite_eq_left hs] at h2 h3 ⊢; linarith
        · rw [ite_eq_right hs] at h2 h3 ⊢; linarith
  exact key _ x rfl

end Gaps
