import Gaps.AltList
import Gaps.GammaEq
import Gaps.Angles

/-! # The strength of the pole, evaluated and summed over all alternating shapes with `k` gaps -/

namespace Gaps

/-! ### The number of stretched bars above a row -/

theorem cross_cases {l : List ℕ} (B : Bar l) :
    (B.1.1 % 2 = 0 → cross B) ∧ (B.1.1 % 2 = 1 → IsFst B ∨ IsLst B → ¬ cross B) ∧
      (B.1.1 % 2 = 1 → ¬ IsFst B → ¬ IsLst B → cross B) := by
  refine ⟨fun h => ⟨(kS_single h _).1, (kS_single h _).1⟩, fun h h' hc => ?_,
    fun h h1 h2 => ⟨(kS_mid h h1 h2 _).1, (kS_mid h h1 h2 _).1⟩⟩
  by_cases h1 : IsFst B
  · have := hc.2; rw [(kS_fst h h1 _).1] at this; exact absurd this (by decide)
  · have := hc.1; rw [(kS_lst h h1 (h'.resolve_left h1) _).1] at this; exact absurd this (by decide)

theorem J_eq {l : List ℕ} (ha : Alt l) (r : ℕ) : J l r = ∑ i ∈ Finset.range l.length,
    rowS (fun i => if i < r then 1 else 0) (fun _ => 0) (fun i => if i < r then 1 else 0) i
      (l.getD i 0) := by
  rw [J, Finset.card_filter]
  refine sum_bars ha _ _ _ _ (fun B h => ?_) (fun B h h' => ?_) fun B h h1 h2 => ?_
  · simp [(cross_cases B).1 h]
  · simp [(cross_cases B).2.1 h h']
  · simp [(cross_cases B).2.2 h h1 h2]

theorem J_cons (b : Bool) (ts : List Bool) (r : ℕ) : J (alt (b :: ts)) r = J (alt ts) r +
    (if b = true ∧ 2 * ts.length + 1 < r then 1 else 0) + if 2 * ts.length + 2 < r then 1 else 0 := by
  rw [J_eq (alt_Alt _), J_eq (alt_Alt _), sum_rows_cons]
  congr 2
  cases b <;> simp

theorem J_full (ts : List Bool) (r : ℕ) (h : (alt ts).length ≤ r) : J (alt ts) r = gs ts + 1 := by
  induction ts with
  | nil =>
    rw [J_eq (alt_Alt _)]
    have h : 1 ≤ r := h
    have h' : 0 < r := h
    simp [alt, rowS, gs, h']
  | cons b ts ih =>
    rw [alt_length, List.length_cons] at h
    rw [J_cons, ih (by rw [alt_length]; omega), gs, ite_eq_left (show 2 * ts.length + 2 < r by omega)]
    cases b
    · simp
    · rw [ite_eq_left ⟨rfl, by omega⟩]; simp

theorem J_1 (b : Bool) (ts : List Bool) : J (alt (b :: ts)) (2 * ts.length + 1) = gs ts + 1 := by
  rw [J_cons, J_full ts _ (by rw [alt_length])]; simp
theorem J_2 (b : Bool) (ts : List Bool) : J (alt (b :: ts)) (2 * ts.length + 2) =
    gs ts + 1 + if b = true then 1 else 0 := by
  rw [J_cons, J_full ts _ (by rw [alt_length]; omega)]; cases b <;> simp

theorem str_MF {l : List ℕ} (ha : Alt l) : (str (MF l)).card = J l l.length := by
  rw [J, str]
  congr 1; ext B
  have := B.1.2
  rw [Finset.mem_filter, Finset.mem_filter, mem_MF ha, mem_MF ha, cross, Bool.not_eq_true]
  exact ⟨fun h => ⟨h.1, h.2, this⟩, fun h => ⟨h.1, h.2.1⟩⟩

theorem dd_bounds (ts : List Bool) {x : Co (alt ts)} (hx : x ∈ nr (alt ts)) :
    1 ≤ dd x ∧ dd x < gs ts + 1 := by
  have hx := (mem_nr x).1 hx
  have hr := x.1.1.2
  have ha := alt_Alt ts
  have hl : ∀ r, r < (alt ts).length → 1 ≤ r → 1 ≤ J (alt ts) r ∧ J (alt ts) r < gs ts + 1 := by
    intro r h1 h2
    constructor
    · refine Finset.card_pos.2 ⟨⟨⟨0, by omega⟩, ⟨0, alt_pos ts _ (List.getElem_mem _)⟩⟩, ?_⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cross_cases _).1 rfl, h2⟩
    · rw [← J_full ts _ le_rfl]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun B hB => ?_) |>.2
        ⟨⟨⟨(alt ts).length - 1, by omega⟩, ⟨0, alt_pos ts _ (List.getElem_mem _)⟩⟩, ?_, ?_⟩)
      · obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 hB
        exact Finset.mem_filter.2 ⟨h3, h4, by omega⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (cross_cases _).1 (by
          have := ha.1; simp only; omega), by simp only; omega⟩
      · intro h; have := (Finset.mem_filter.1 h).2.2; simp only at this; omega
  have := hl _ hr (by omega)
  unfold dd
  split_ifs
  · exact this
  · omega

/-! ### The product of the pole factors -/

noncomputable def den (z : ℂ) : List Bool → ℂ
  | [] => 1
  | b :: ts => den z ts * (((1 - z ^ (gs ts + 1)) ^ 2 * (1 - z) ^ 2 * if b = true then (1 - z) ^ 2 else 1)
      * (1 - z ^ (gs ts + 1 + if b = true then 1 else 0)) ^ 2)

theorem den_rows (z : ℂ) {l : List ℕ} (ha : Alt l) : ∏ x ∈ nr l, (1 - z ^ dd x) =
    ∏ i ∈ Finset.range l.length, rowP (fun i => if i = 0 then 1 else (1 - z ^ J l i) ^ 2)
      (fun i => (1 - z ^ J l i) * (1 - z)) (fun _ => (1 - z) ^ 2) i (l.getD i 0) := by
  rw [prod_nr]
  refine prod_bars ha _ _ _ _ (fun B h => ?_) (fun B h h' => ?_) fun B h h1 h2 => ?_
  · by_cases h0 : B.1.1 = 0
    · simp [h0]
    · rw [ite_eq_right h0, ite_eq_right h0, dd, dd, (kS_single h _).2, (kS_single h _).2]; simp; ring
  · rw [ite_eq_right (by omega), dd, dd]
    by_cases h1 : IsFst B
    · rw [(kS_fst h h1 _).2, (kS_fst h h1 _).2]; simp
    · rw [(kS_lst h h1 (h'.resolve_left h1) _).2, (kS_lst h h1 (h'.resolve_left h1) _).2]; simp; ring
  · rw [ite_eq_right (by omega), dd, dd, (kS_mid h h1 h2 _).2, (kS_mid h h1 h2 _).2]; simp; ring

theorem den_eq (z : ℂ) (ts : List Bool) : ∏ x ∈ nr (alt ts), (1 - z ^ dd x) = den z ts := by
  rw [den_rows z (alt_Alt ts)]
  induction ts with
  | nil => simp [alt, rowP, den]
  | cons b ts ih =>
    rw [prod_rows_cons, den, ← ih, mul_assoc]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hi := Finset.mem_range.1 hi
      rw [alt_length] at hi
      have : J (alt (b :: ts)) i = J (alt ts) i := by
        rw [J_cons, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
      unfold rowP; simp only [this]
    · rw [ite_eq_right (show ¬ 2 * ts.length + 2 = 0 by omega), J_1, J_2]
      generalize 1 - z ^ (gs ts + 1 + if b = true then 1 else 0) = q
      generalize 1 - z ^ (gs ts + 1) = p
      generalize 1 - z = u
      cases b
      · simp only [Bool.false_eq_true, ite_false]; ring
      · simp only [ite_true]; ring

/-! ### The size of the base point -/

def siz (A : ℤ) : List Bool → ℤ
  | [] => A + 1
  | b :: ts => siz A ts + (2 + if b = true then A - 2 * ts.length - 1 else 0) + (A - 2 * ts.length - 1)

theorem size_pt (A : ℤ) (ts : List Bool) : sizeC (pt (l := alt ts) A) = siz A ts := by
  have h : ∀ {l : List ℕ}, Alt l → sizeC (pt (l := l) A) = ∑ i ∈ Finset.range l.length,
      rowS (fun i => A - 2 * ((i / 2 : ℕ) : ℤ) + 1) (fun _ => 1)
        (fun i => A - 2 * ((i / 2 : ℕ) : ℤ) - 1) i (l.getD i 0) := by
    intro l ha
    refine sum_bars ha _ _ _ _ (fun B h => ?_) (fun B h h' => ?_) fun B h h1 h2 => ?_
    · simp only [pt, dep, (kS_single h _).1, (kS_single h _).2]; simp; ring
    · by_cases h1 : IsFst B
      · simp only [pt, dep, (kS_fst h h1 _).1, (kS_fst h h1 _).2]; simp
      · have h2 := h'.resolve_left h1
        simp only [pt, dep, (kS_lst h h1 h2 _).1, (kS_lst h h1 h2 _).2]; simp
    · simp only [pt, dep, (kS_mid h h1 h2 _).1, (kS_mid h h1 h2 _).2]; simp; ring
  rw [h (alt_Alt ts)]
  induction ts with
  | nil => simp [alt, rowS, siz]
  | cons b ts ih =>
    rw [sum_rows_cons, ih, siz]
    have e1 : (2 * ts.length + 1) / 2 = ts.length := by omega
    have e2 : (2 * ts.length + 2) / 2 = ts.length + 1 := by omega
    rw [e1, e2]
    cases b <;> simp <;> ring

theorem siz_A (A : ℤ) (ts : List Bool) : siz A ts = siz 0 ts + A * (gs ts + 1 : ℕ) := by
  induction ts with
  | nil => simp [siz, gs]; ring
  | cons b ts ih => rw [siz, siz, ih, gs]; cases b <;> simp <;> ring

/-! ### The signed sum -/

theorem gam_rows {l : List ℕ} (hp : ∀ a ∈ l, 1 ≤ a) (ha : Alt l) : gam l =
    ∏ i ∈ Finset.range l.length, if i % 2 = 1 then (if l.getD i 0 = 3 then (1 : ℤ) else -3) else 1 := by
  rw [gam_eq hp ha, Finset.prod_range, ← Finset.prod_filter]
  rw [Finset.prod_subtype (p := fun i : Fin l.length => i.1 % 2 = 1) _ (by simp)]
  exact Finset.prod_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ i.1.2]

theorem gam_cons (b : Bool) (ts : List Bool) :
    gam (alt (b :: ts)) = gam (alt ts) * if b = true then 1 else -3 := by
  rw [gam_rows (alt_pos _) (alt_Alt _), gam_rows (alt_pos _) (alt_Alt _), alt_length, List.length_cons,
    show 2 * (ts.length + 1) + 1 = 2 * ts.length + 1 + 1 + 1 by ring,
    Finset.prod_range_succ, Finset.prod_range_succ, alt_getD_1, alt_length]
  rw [ite_eq_right (show ¬ (2 * ts.length + 1 + 1) % 2 = 1 by omega), mul_one,
    ite_eq_left (show (2 * ts.length + 1) % 2 = 1 by omega)]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [alt_getD_lt b ts (Finset.mem_range.1 hi)]
  · cases b <;> simp

theorem gam_nil : gam (alt []) = 1 := by
  rw [gam_rows (alt_pos _) (alt_Alt _)]; simp [alt]

/-! ### The closed form -/

/-- The positive numbers `1 / |1 - z^j|²`. -/
noncomputable def sig (z : ℂ) (j : ℕ) : ℝ := (Complex.normSq (1 - z ^ j))⁻¹

theorem sq_inv {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) :
    ((1 - z ^ j) ^ 2)⁻¹ = -(sig z j : ℂ) * z ^ (-(j : ℤ)) := by
  have h0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hj : z ^ j ≠ 0 := pow_ne_zero _ h0
  have hc : (starRingEnd ℂ) (z ^ j) * z ^ j = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hz]; norm_num
  have h1 : (1 - z ^ j) ^ 2 = -(z ^ j * (Complex.normSq (1 - z ^ j) : ℂ)) := by
    rw [← Complex.mul_conj, map_sub, map_one]; linear_combination -(1 - z ^ j) * hc
  rw [h1, sig, zpow_neg, zpow_natCast, Complex.ofReal_inv, inv_neg, mul_inv]; ring

noncomputable def rr (z : ℂ) : List Bool → ℂ
  | [] => 1
  | b :: ts => rr z ts * if b = true then sig z (gs ts + 1) * sig z (gs ts + 2) * z ^ (-3 : ℤ)
      else 3 * (sig z (gs ts + 1) : ℂ) ^ 2

theorem closed_form {z : ℂ} (hz : ‖z‖ = 1) (ts : List Bool) :
    (gam (alt ts) : ℂ) * z ^ siz 0 ts * (den z ts)⁻¹ =
      z ^ (-1 + (2 - 2 * (ts.length : ℤ)) * (gs ts + 1)) * (sig z 1 : ℂ) ^ gs ts * rr z ts := by
  have h0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; exact zero_ne_one hz
  have i1 := sq_inv hz 1
  rw [pow_one] at i1
  induction ts with
  | nil => simp [gam_nil, siz, den, gs, rr]
  | cons b ts ih =>
    have j1 := sq_inv hz (gs ts + 1)
    have j2 := sq_inv hz (gs ts + 2)
    rw [gam_cons, siz, den, gs, rr, List.length_cons]
    cases b
    · simp only [Bool.false_eq_true, ite_false, mul_one, add_zero]
      have e1 : z ^ (siz 0 ts + 2 + (0 - 2 * (ts.length : ℤ) - 1)) =
          z ^ siz 0 ts * z ^ (1 - 2 * (ts.length : ℤ)) := by rw [← zpow_add₀ h0]; congr 1; ring
      have e2 : z ^ (-1 + (2 - 2 * ((ts.length + 1 : ℕ) : ℤ)) * ((gs ts + 1 : ℕ) + 1)) =
          z ^ (-1 + (2 - 2 * (ts.length : ℤ)) * (gs ts + 1)) *
            (z ^ (1 - 2 * (ts.length : ℤ)) * z ^ (-((gs ts + 1 : ℕ) : ℤ)) * z ^ (-((1 : ℕ) : ℤ))
              * z ^ (-((gs ts + 1 : ℕ) : ℤ))) := by
        rw [← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; push_cast; ring
      rw [e1, e2, mul_inv, mul_inv, mul_inv, i1, j1, pow_succ]
      push_cast
      linear_combination (-3 * z ^ (1 - 2 * (ts.length : ℤ)) * (-(sig z (gs ts + 1) : ℂ) *
        z ^ (-((gs ts : ℤ) + 1)) * (-(sig z 1 : ℂ) * z ^ (-(1 : ℤ))) * (-(sig z (gs ts + 1) : ℂ) *
        z ^ (-((gs ts : ℤ) + 1))))) * ih
    · simp only [ite_true, mul_one]
      have e1 : z ^ (siz 0 ts + (2 + (0 - 2 * (ts.length : ℤ) - 1)) + (0 - 2 * (ts.length : ℤ) - 1)) =
          z ^ siz 0 ts * z ^ (-4 * (ts.length : ℤ)) := by rw [← zpow_add₀ h0]; congr 1; ring
      have e2 : z ^ (-1 + (2 - 2 * ((ts.length + 1 : ℕ) : ℤ)) * ((gs ts + 2 : ℕ) + 1)) * z ^ (-3 : ℤ) =
          z ^ (-1 + (2 - 2 * (ts.length : ℤ)) * (gs ts + 1)) *
            (z ^ (-4 * (ts.length : ℤ)) * z ^ (-((gs ts + 1 : ℕ) : ℤ)) * z ^ (-((1 : ℕ) : ℤ))
              * z ^ (-((1 : ℕ) : ℤ)) * z ^ (-((gs ts + 2 : ℕ) : ℤ))) := by
        rw [← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0,
          ← zpow_add₀ h0]; congr 1; push_cast; ring
      have e3 : gs ts + 1 + 1 = gs ts + 2 := rfl
      rw [e1, e3, mul_inv, mul_inv, mul_inv, mul_inv, i1, j1, j2, pow_add]
      push_cast at e2 ⊢
      linear_combination (z ^ (-4 * (ts.length : ℤ)) * (-(sig z (gs ts + 1) : ℂ) *
        z ^ (-((gs ts : ℤ) + 1)) * (-(sig z 1 : ℂ) * z ^ (-(1 : ℤ))) * (-(sig z 1 : ℂ) * z ^ (-(1 : ℤ))) *
        (-(sig z (gs ts + 2) : ℂ) * z ^ (-((gs ts : ℤ) + 2))))) * ih
        - (sig z 1 : ℂ) ^ gs ts * (sig z 1 : ℂ) ^ 2 * rr z ts * sig z (gs ts + 1) * sig z (gs ts + 2) * e2

/-! ### The sum over all shapes with `k` gaps -/

def TT : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false]}
  | k + 2 => (TT (k + 1)).image (false :: ·) ∪ (TT k).image (true :: ·)

theorem mem_TT : ∀ (k : ℕ) (ts : List Bool), ts ∈ TT k ↔ gs ts = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ts
    match k with
    | 0 => cases ts with
      | nil => simp [TT, gs]
      | cons b t => cases b <;> simp [TT, gs]
    | 1 => cases ts with
      | nil => simp [TT, gs]
      | cons b t =>
        cases b
        · have : gs t = 0 ↔ t = [] := by
            rw [← ih 0 (by omega) t]; simp [TT]
          simp [TT, gs, this]
        · simp [TT, gs]
    | k + 2 =>
      cases ts with
      | nil => simp [TT, gs]
      | cons b t =>
        cases b
        · simp [TT, gs, ih (k + 1) (by omega) t]
        · simp [TT, gs, ih k (by omega) t]

theorem sum_rr (z : ℂ) : ∀ k, ∑ ts ∈ TT k, rr z ts = Rk (sig z) (z ^ (-3 : ℤ)) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [TT, rr, Rk]
    | 1 => simp [TT, rr, Rk, gs]
    | k + 2 =>
      rw [TT, Finset.sum_union, Finset.sum_image (by simp), Finset.sum_image (by simp), Rk,
        ← ih (k + 1) (by omega), ← ih k (by omega), Finset.mul_sum, Finset.mul_sum]
      · congr 1
        · refine Finset.sum_congr rfl fun ts h => ?_
          rw [rr, (mem_TT _ _).1 h]; simp; ring
        · refine Finset.sum_congr rfl fun ts h => ?_
          rw [rr, (mem_TT _ _).1 h]; simp; ring
      · rw [Finset.disjoint_left]
        intro ts h1 h2
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨b, _, h⟩ := Finset.mem_image.1 h2
        simp at h

end Gaps
