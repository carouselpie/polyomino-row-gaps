import Gaps.TreeFar

/-!
# The signed sum over the sets of contacts of an alternating shape

`gam l` is the sum of the coefficients `cE E` over the sets `E` that contain all outer contacts. By
inclusion and exclusion it is a signed sum over the sets of removed outer contacts, and it factors
over the rows: `-3` for a row of 2 bars and `1` for a row of 3 bars.
-/

namespace Gaps
variable {l : List ℕ}

open Classical in
noncomputable def gam (l : List ℕ) : ℤ := ∑ E ∈ (pairs l).powerset, if Outer E then cE E else 0

/-! ### Inclusion and exclusion -/

theorem incl_excl {α : Type*} [DecidableEq α] (c g : Finset α → ℤ) (T O : Finset α) (_hO : O ⊆ T)
    (h : ∀ U ⊆ T, ∑ E ∈ U.powerset, c E = g U) :
    (∑ E ∈ T.powerset, if O ⊆ E then c E else 0) = ∑ D ∈ O.powerset, (-1) ^ D.card * g (T \ D) := by
  have e1 : ∀ D ∈ O.powerset, (-1 : ℤ) ^ D.card * g (T \ D) =
      ∑ E ∈ T.powerset, (-1) ^ D.card * if D ⊆ O \ E then c E else 0 := fun D hD => by
    have hD := Finset.mem_powerset.1 hD
    rw [← h _ Finset.sdiff_subset, ← Finset.mul_sum, ← Finset.sum_filter]
    congr 2
    ext E
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro h; exact ⟨h.trans Finset.sdiff_subset, fun x hx => Finset.mem_sdiff.2
        ⟨hD hx, fun hE => (Finset.mem_sdiff.1 (h hE)).2 hx⟩⟩
    · rintro ⟨h1, h2⟩ x hx
      exact Finset.mem_sdiff.2 ⟨h1 hx, fun hd => (Finset.mem_sdiff.1 (h2 hd)).2 hx⟩
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun E _ => ?_
  have e2 : ∑ D ∈ O.powerset, ((-1 : ℤ) ^ D.card * if D ⊆ O \ E then c E else 0) =
      (∑ D ∈ (O \ E).powerset, (-1 : ℤ) ^ D.card) * c E := by
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.powerset_mono.2 (Finset.sdiff_subset (t := E)))]
    · exact Finset.sum_congr rfl fun D hD => by rw [ite_eq_left (Finset.mem_powerset.1 hD)]
    · intro D _ hD; rw [ite_eq_right fun h => hD (Finset.mem_powerset.2 h), mul_zero]
  rw [e2]
  by_cases hE : O ⊆ E
  · rw [ite_eq_left hE, Finset.sdiff_eq_empty_iff_subset.2 hE]; simp
  · rw [ite_eq_right hE, Finset.sum_powerset_neg_one_pow_card_of_nonempty, zero_mul]
    rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.sdiff_eq_empty_iff_subset]; exact hE

/-! ### Connectivity, row by row -/

def upC (G : Finset (Bar l × Bar l)) (B : Bar l) : Prop := ∃ P, (P, B) ∈ G
def dnC (G : Finset (Bar l × Bar l)) (B : Bar l) : Prop := ∃ P, (B, P) ∈ G

theorem conn_alt (ha : Alt l) {G : Finset (Bar l × Bar l)} (hG : G ⊆ pairs l) :
    ConnB G ↔ ∀ i, i < l.length → i % 2 = 1 →
      (∃ B : Bar l, B.1.1 = i ∧ upC G B ∧ dnC G B) ∧ ∀ B : Bar l, B.1.1 = i → upC G B ∨ dnC G B := by
  have hrow : ∀ {B B' : Bar l}, (B, B') ∈ G → B.1.1 + 1 = B'.1.1 := fun h =>
    (Finset.mem_filter.1 (hG h)).2
  have single : ∀ B B' : Bar l, B.1.1 = B'.1.1 → B.1.1 % 2 = 0 → B = B' := fun B B' h he => by
    have h1 := (ha.2 _ B.1.2).1 he; have h2 := (ha.2 _ B'.1.2).1 (by omega)
    have := B.2.2; have := B'.2.2
    exact bar_ext h (by omega)
  have sing : ∀ i (hi : i < l.length), i % 2 = 0 → ∃ B : Bar l, B.1.1 = i := fun i hi he =>
    ⟨⟨⟨i, hi⟩, ⟨0, by have := (ha.2 i hi).1 he; simp only; omega⟩⟩, rfl⟩
  have hodd := ha.1
  constructor
  · intro hc i hi ho
    obtain ⟨P, hP⟩ := sing (i - 1) (by omega) (by omega)
    obtain ⟨Q, hQ⟩ := sing (i + 1) (by omega) (by omega)
    constructor
    · obtain ⟨u, _, hu, v, _, hv, huv⟩ := exists_crossing
        (P := {B : Bar l | B.1.1 < i ∨ (B.1.1 = i ∧ upC G B)}) hc (x := P) (y := Q) trivial
        (Or.inl (by omega)) trivial (fun h => by rcases h with h | ⟨h, _⟩ <;> omega)
      have hv1 : ¬ v.1.1 < i := fun h => hv (Or.inl h)
      have hv2 : v.1.1 = i → ¬ upC G v := fun h h' => hv (Or.inr ⟨h, h'⟩)
      rcases huv with h | h
      · have := hrow h
        rcases hu with hu | ⟨hu, hu'⟩
        · exact absurd ⟨u, h⟩ (hv2 (by omega))
        · exact ⟨u, hu, hu', v, h⟩
      · have := hrow h
        rcases hu with hu | ⟨hu, _⟩ <;> omega
    · intro B hB
      obtain ⟨u, _, hu, v, _, _, huv⟩ := exists_crossing (P := {D : Bar l | D = B}) hc
        (x := B) (y := P) trivial rfl trivial (fun h => by have h : P = B := h; subst h; omega)
      obtain rfl : u = B := hu
      rcases huv with h | h
      · exact Or.inr ⟨v, h⟩
      · exact Or.inl ⟨v, h⟩
  · intro h
    obtain ⟨R, hR⟩ := sing 0 (by omega) rfl
    have lk : ∀ {B B'}, (B, B') ∈ G → Conn (bg G) Set.univ B B' := fun h =>
      Conn.single trivial trivial (Or.inl h)
    have lk' : ∀ {B B'}, (B, B') ∈ G → Conn (bg G) Set.univ B' B := fun h =>
      Conn.single trivial trivial (Or.inr h)
    have sgl : ∀ n, ∀ B : Bar l, B.1.1 = 2 * n → Conn (bg G) Set.univ R B ∧
        Conn (bg G) Set.univ B R := by
      intro n
      induction n with
      | zero => intro B hB; rw [single B R (by omega) (by omega)]; exact ⟨Conn.refl, Conn.refl⟩
      | succ n ih =>
        intro B hB
        have := B.1.2
        obtain ⟨D, hD, ⟨P, hP⟩, Q, hQ⟩ := (h (2 * n + 1) (by omega) (by omega)).1
        have r1 := hrow hP; have r2 := hrow hQ
        obtain rfl := single Q B (by omega) (by omega)
        obtain ⟨i1, i2⟩ := ih P (by omega)
        exact ⟨(i1.trans (lk hP)).trans (lk hQ), ((lk' hQ).trans (lk' hP)).trans i2⟩
    have all : ∀ B : Bar l, Conn (bg G) Set.univ R B ∧ Conn (bg G) Set.univ B R := by
      intro B
      rcases Nat.mod_two_eq_zero_or_one B.1.1 with he | he
      · exact sgl (B.1.1 / 2) B (by omega)
      · rcases (h _ B.1.2 he).2 B rfl with ⟨P, hP⟩ | ⟨P, hP⟩
        · have := hrow hP
          obtain ⟨i1, i2⟩ := sgl (P.1.1 / 2) P (by omega)
          exact ⟨i1.trans (lk hP), (lk' hP).trans i2⟩
        · have := hrow hP
          obtain ⟨i1, i2⟩ := sgl (P.1.1 / 2) P (by omega)
          exact ⟨i1.trans (lk' hP), (lk hP).trans i2⟩
    exact fun x _ y _ => (all x).2.trans (all y).1

/-! ### Sums over subsets of a product -/

theorem sum_rows {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    (h : ι → Finset Q → ℤ) :
    ∑ F : Finset (ι × Q), ∏ i, h i (Finset.univ.filter fun q => (i, q) ∈ F) =
      ∏ i, ∑ G : Finset Q, h i G := by
  rw [Fintype.prod_sum]
  let e : Finset (ι × Q) ≃ (ι → Finset Q) :=
    { toFun := fun F i => Finset.univ.filter fun q => (i, q) ∈ F
      invFun := fun f => Finset.univ.filter fun p => p.2 ∈ f p.1
      left_inv := fun F => by ext ⟨i, q⟩; simp
      right_inv := fun f => by funext i; ext q; simp }
  exact Fintype.sum_equiv e _ _ fun F => rfl

theorem sign_rows {ι Q : Type*} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    (F : Finset (ι × Q)) :
    (-1 : ℤ) ^ F.card = ∏ i, (-1 : ℤ) ^ (Finset.univ.filter fun q => (i, q) ∈ F).card := by
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Finset.card_bij (fun q _ => (i, q)) (fun q hq => ?_) (fun a _ b _ h => (Prod.mk.inj h).2)
    fun p hp => ?_).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact ⟨hq, trivial⟩
  · obtain ⟨a, b⟩ := p
    obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hp
    exact ⟨b, by simpa using h1, rfl⟩

/-- The condition on the removed contacts of a row: `(side, up/down)`. -/
def ok (three : Bool) (F : Finset (Bool × Bool)) : Bool :=
  (three || (decide ((false, true) ∉ F) && decide ((false, false) ∉ F)) ||
    (decide ((true, true) ∉ F) && decide ((true, false) ∉ F))) &&
  (decide ((false, true) ∉ F) || decide ((false, false) ∉ F)) &&
  (decide ((true, true) ∉ F) || decide ((true, false) ∉ F))

theorem sum_ok (b : Bool) : ∑ F : Finset (Bool × Bool), (-1 : ℤ) ^ F.card * (if ok b F = true then 1 else 0)
    = if b = true then 1 else -3 := by
  cases b <;> decide +kernel

end Gaps
