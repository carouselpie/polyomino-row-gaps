import Gaps.Polar
import Gaps.Line

/-!
# The coordinates of an alternating shape as two rooted trees

Far along the cut `MF l`, the coordinates that stay and those that move form two trees, rooted in
row `0`. Every other coordinate `x` has a parent `par x` and one constraint `tc x` with it.
-/

namespace Gaps
variable {l : List ℕ}

theorem co_ext {x y : Co l} (h1 : x.1.1.1 = y.1.1.1) (h2 : x.1.2.1 = y.1.2.1) (h3 : x.2 = y.2) :
    x = y := by
  obtain ⟨⟨i, j⟩, a⟩ := x; obtain ⟨⟨i', j'⟩, b⟩ := y
  obtain rfl : i = i' := Fin.ext h1
  obtain rfl : j = j' := Fin.ext h2
  obtain rfl : a = b := h3
  rfl

theorem bar_ext {B B' : Bar l} (h1 : B.1.1 = B'.1.1) (h2 : B.2.1 = B'.2.1) : B = B' :=
  congrArg Prod.fst (co_ext (x := (B, false)) (y := (B', false)) h1 h2 rfl)

instance : DecidablePred (IsFst (l := l)) := fun B => inferInstanceAs (Decidable (B.2.1 = 0))
instance : DecidablePred (IsLst (l := l)) := fun B =>
  inferInstanceAs (Decidable (B.2.1 + 1 = l[B.1.1]'B.1.2))
instance : DecidablePred (Mst (l := l)) := fun x => by unfold Mst; infer_instance

/-- Does the coordinate move? -/
def S (x : Co l) : Bool :=
  if x.1.1.1 % 2 = 0 then x.2 else if IsFst x.1 then false else if IsLst x.1 then true else x.2

/-- The kind: single bar 0; inner end of an outer bar 1; outer end 2; middle bar 3. -/
def kd (x : Co l) : ℕ :=
  if x.1.1.1 % 2 = 0 then 0 else if IsFst x.1 then (if x.2 = true then 1 else 2) else
    if IsLst x.1 then (if x.2 = true then 2 else 1) else 3

/-- The central coordinate of a row on side `s`. -/
def hub (hp : ∀ a ∈ l, 1 ≤ a) (r : ℕ) (hr : r < l.length) (s : Bool) : Co l :=
  have h0 : 0 < l[r] := hp _ (List.getElem_mem hr)
  if r % 2 = 0 then (⟨⟨r, hr⟩, ⟨0, h0⟩⟩, s)
  else if s = true then (⟨⟨r, hr⟩, ⟨l[r] - 1, Nat.sub_lt h0 one_pos⟩⟩, false)
  else (⟨⟨r, hr⟩, ⟨0, h0⟩⟩, true)

/-- What a coordinate can be. -/
inductive Cls4 (x : Co l) : Prop
  | single (h : x.1.1.1 % 2 = 0) (h1 : x.1.2.1 = 0) (h2 : l[x.1.1.1]'x.1.1.2 = 1)
      (hs : S x = x.2) (hk : kd x = 0)
  | fst (h : x.1.1.1 % 2 = 1) (h1 : x.1.2.1 = 0) (h2 : 2 ≤ l[x.1.1.1]'x.1.1.2) (h3 : l[x.1.1.1]'x.1.1.2 ≤ 3)
      (hs : S x = false) (hk : kd x = if x.2 = true then 1 else 2)
  | lst (h : x.1.1.1 % 2 = 1) (h1 : x.1.2.1 + 1 = l[x.1.1.1]'x.1.1.2) (h2 : 2 ≤ l[x.1.1.1]'x.1.1.2)
      (h3 : l[x.1.1.1]'x.1.1.2 ≤ 3) (hs : S x = true) (hk : kd x = if x.2 = true then 2 else 1)
  | mid (h : x.1.1.1 % 2 = 1) (h1 : x.1.2.1 = 1) (h2 : l[x.1.1.1]'x.1.1.2 = 3)
      (hs : S x = x.2) (hk : kd x = 3)

theorem cls4 (ha : Alt l) (x : Co l) : Cls4 x := by
  have hj := x.1.2.2
  have h := ha.2 x.1.1.1 x.1.1.2
  rcases Nat.mod_two_eq_zero_or_one x.1.1.1 with he | he
  · have := h.1 he
    exact .single he (by omega) this (by simp [S, he]) (by simp [kd, he])
  · have h := h.2 he
    by_cases h1 : x.1.2.1 = 0
    · have h1' : IsFst x.1 := h1
      exact .fst he h1 (by omega) (by omega) (by simp [S, he, h1']) (by simp [kd, he, h1'])
    · have h1' : ¬ IsFst x.1 := h1
      by_cases h2 : x.1.2.1 + 1 = l[x.1.1.1]'x.1.1.2
      · have h2' : IsLst x.1 := h2
        exact .lst he h2 (by omega) (by omega) (by simp [S, he, h1', h2']) (by simp [kd, he, h1', h2'])
      · have h2' : ¬ IsLst x.1 := h2
        exact .mid he (by omega) (by omega) (by simp [S, he, h1', h2']) (by simp [kd, he, h1', h2'])

theorem S_iff (ha : Alt l) (x : Co l) : S x = true ↔ Mst x := by
  unfold Mst
  rcases cls4 ha x with ⟨h, h1, h2, hs, hk⟩ | ⟨h, h1, h2, h3, hs, hk⟩ | ⟨h, h1, h2, h3, hs, hk⟩ | ⟨h, h1, h2, hs, hk⟩
  · simp [h, hs]
  · have a : IsFst x.1 := h1
    have b : ¬ IsLst x.1 := fun b => by have b : x.1.2.1 + 1 = _ := b; omega
    simp [h, hs, a, b]
  · have b : IsLst x.1 := h1
    simp [h, hs, b]
  · have a : ¬ IsFst x.1 := fun a => by have a : x.1.2.1 = 0 := a; omega
    have b : ¬ IsLst x.1 := fun b => by have b : x.1.2.1 + 1 = _ := b; omega
    simp [h, hs, a, b]

theorem mem_MF (ha : Alt l) (x : Co l) : x ∈ MF l ↔ S x = true := by
  rw [S_iff ha]; simp [MF]

section
variable (hp : ∀ a ∈ l, 1 ≤ a) (ha : Alt l)

theorem hub_row (r : ℕ) (hr : r < l.length) (s : Bool) : (hub hp r hr s).1.1.1 = r := by
  unfold hub; dsimp only; split_ifs <;> rfl

include ha in
theorem hub_spec (r : ℕ) (hr : r < l.length) (s : Bool) :
    S (hub hp r hr s) = s ∧ kd (hub hp r hr s) = r % 2 := by
  have h := ha.2 r hr
  rcases Nat.mod_two_eq_zero_or_one r with he | he
  · have : hub hp r hr s = (⟨⟨r, hr⟩, ⟨0, hp _ (List.getElem_mem hr)⟩⟩, s) := by simp [hub, he]
    rw [this]; simp [S, kd, he]
  · have h := h.2 he
    cases s
    · have : hub hp r hr false = (⟨⟨r, hr⟩, ⟨0, hp _ (List.getElem_mem hr)⟩⟩, true) := by simp [hub, he]
      rw [this]; simp [S, kd, he, IsFst]
    · have : hub hp r hr true = (⟨⟨r, hr⟩, ⟨l[r] - 1, (by omega : l[r] - 1 < l[r])⟩⟩, false) := by simp [hub, he]
      rw [this]
      have a : ¬ (l[r] - 1 = 0) := by omega
      have b : l[r] - 1 + 1 = l[r] := by omega
      simp [S, kd, he, IsFst, IsLst, a, b]

include ha in
/-- A coordinate of kind 0 or 1 is the hub of its row and side. -/
theorem eq_hub {x : Co l} (hk : kd x ≤ 1) : x = hub hp x.1.1.1 x.1.1.2 (S x) := by
  rcases cls4 ha x with ⟨h, h1, h2, hs, hk'⟩ | ⟨h, h1, h2, h3, hs, hk'⟩ | ⟨h, h1, h2, h3, hs, hk'⟩ | ⟨h, h1, h2, hs, hk'⟩
  · rw [hs]
    have : hub hp x.1.1.1 x.1.1.2 x.2 = (⟨⟨_, x.1.1.2⟩, ⟨0, hp _ (List.getElem_mem _)⟩⟩, x.2) := by simp [hub, h]
    rw [this]; exact co_ext rfl h1 rfl
  · have hx : x.2 = true := by
      by_contra hx; rw [hk', ite_eq_right hx] at hk; omega
    rw [hs]
    have : hub hp x.1.1.1 x.1.1.2 false = (⟨⟨_, x.1.1.2⟩, ⟨0, hp _ (List.getElem_mem _)⟩⟩, true) := by simp [hub, h]
    rw [this]; exact co_ext rfl h1 hx
  · have hx : x.2 = false := by
      by_contra hx; rw [hk', ite_eq_left (by simpa using hx)] at hk; omega
    rw [hs]
    have : hub hp x.1.1.1 x.1.1.2 true = (⟨⟨_, x.1.1.2⟩, ⟨l[x.1.1.1]'x.1.1.2 - 1,
        (by omega : l[x.1.1.1]'x.1.1.2 - 1 < l[x.1.1.1]'x.1.1.2)⟩⟩, false) := by simp [hub, h]
    rw [this]; exact co_ext rfl (by simp only; omega) hx
  · omega

/-- The row of the parent, and the parent. -/
def rp (x : Co l) : ℕ := if kd x ≤ 1 then x.1.1.1 - 1 else x.1.1.1
theorem rp_lt (x : Co l) : rp x < l.length := by have := x.1.1.2; unfold rp; split_ifs <;> omega
def par (x : Co l) : Co l := hub hp (rp x) (rp_lt x) (S x)

theorem par_row (x : Co l) : (par hp x).1.1.1 = rp x := hub_row ..
include ha in
theorem par_S (x : Co l) : S (par hp x) = S x := (hub_spec hp ha ..).1
include ha in
theorem par_kd (x : Co l) : kd (par hp x) ≤ 1 := by
  have := (hub_spec hp ha (rp x) (rp_lt x) (S x)).2; unfold par; omega

/-- The constraint between a coordinate and its parent. -/
def tc (x : Co l) : Co l × Co l × ℤ :=
  if S x = (kd x == 0 || kd x == 2) then (par hp x, x, if kd x = 3 then 2 else 0)
  else (x, par hp x, if kd x = 3 then 2 else 0)

/-- The signed slack. -/
def L (x : Co l) (v : Co l → ℤ) : ℤ := (if S x = true then -1 else 1) * (v x - v (par hp x))

/-- The condition on the slack. -/
def cond (k : ℕ) (z : ℤ) : Prop := if k = 1 then 0 ≤ z else if k = 3 then 2 ≤ z else z ≤ 0
instance (k : ℕ) (z : ℤ) : Decidable (cond k z) := by unfold cond; infer_instance

theorem kd_le (x : Co l) : kd x ≤ 3 := by unfold kd; split_ifs <;> omega

theorem tc_sat (x : Co l) (v : Co l → ℤ) :
    v (tc hp x).1 + (tc hp x).2.2 ≤ v (tc hp x).2.1 ↔ cond (kd x) (L hp x v) := by
  have hk := kd_le x
  unfold tc L cond
  generalize kd x = k at *
  interval_cases k <;> cases S x <;> simp <;> omega

theorem tc_side (x : Co l) : ((tc hp x).1 = x ∧ (tc hp x).2.1 = par hp x) ∨
    ((tc hp x).1 = par hp x ∧ (tc hp x).2.1 = x) := by
  unfold tc; split_ifs <;> simp

end
end Gaps
