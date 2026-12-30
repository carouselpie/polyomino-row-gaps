import Gaps.RowCount
import Gaps.Link
import Gaps.Assembly

/-!
# Moments of shapes as signed sums over sets of contacts

The indicator of "the touching bars join everything" is a signed sum, over the sets `E` of pairs
that join everything, of the indicator of "all pairs of `E` touch". So the moments of a shape are
signed sums of series of systems of difference constraints.
-/

namespace Gaps
open PowerSeries

variable {l : List ℕ}

open Classical in
/-- The coefficient of the set `E`. -/
noncomputable def cE (E : Finset (Bar l × Bar l)) : ℤ :=
  ∑ E' ∈ E.powerset, (-1) ^ (E.card + E'.card) * if ConnB E' then 1 else 0

theorem ConnB.mono {E E' : Finset (Bar l × Bar l)} (h : E ⊆ E') (hc : ConnB E) : ConnB E' :=
  fun x hx y hy => by
    have key : ∀ y, Conn (bg E) Set.univ x y → Conn (bg E') Set.univ x y := by
      intro y hy
      induction hy with
      | refl => exact Conn.refl
      | tail _ h' ih =>
        exact ih.trans (Conn.single trivial trivial (h'.2.2.imp (fun a => h a) fun a => h a))
    exact key y (hc x hx y hy)

theorem cE_eq_zero {E : Finset (Bar l × Bar l)} (h : ¬ ConnB E) : cE E = 0 :=
  Finset.sum_eq_zero fun E' hE' => by
    rw [ite_eq_right fun h' => h (h'.mono (Finset.mem_powerset.1 hE')), mul_zero]

/-- Möbius inversion on the subsets of a finite set. -/
theorem moebius {α : Type*} [DecidableEq α] (g : Finset α → ℤ) (T : Finset α) :
    ∑ E ∈ T.powerset, ∑ E' ∈ E.powerset, (-1) ^ (E.card + E'.card) * g E' = g T := by
  rw [Finset.sum_comm' (t' := T.powerset) (s' := fun E' => (T \ E').powerset.image (E' ∪ ·))]
  · rw [Finset.sum_eq_single T]
    · rw [Finset.sdiff_self, Finset.powerset_empty, Finset.image_singleton, Finset.sum_singleton,
        Finset.union_empty, ← two_mul, pow_mul]; simp
    · intro E' hE' hne
      have hE' := Finset.mem_powerset.1 hE'
      have hdis : ∀ F ∈ (T \ E').powerset, Disjoint E' F := fun F hF =>
        Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 (Finset.mem_powerset.1 hF hx')).2 hx
      rw [Finset.sum_image]
      · have : ∑ F ∈ (T \ E').powerset, (-1 : ℤ) ^ F.card = 0 :=
          Finset.sum_powerset_neg_one_pow_card_of_nonempty (by
            rw [← Finset.ne_empty_iff_nonempty, Ne, Finset.sdiff_eq_empty_iff_subset]
            exact fun h => hne (Finset.Subset.antisymm hE' h))
        calc _ = ∑ F ∈ (T \ E').powerset, (-1 : ℤ) ^ F.card * g E' :=
              Finset.sum_congr rfl fun F hF => by
                rw [Finset.card_union_of_disjoint (hdis F hF)]
                rw [show E'.card + F.card + E'.card = 2 * E'.card + F.card by ring, pow_add, pow_mul]
                simp
          _ = 0 := by rw [← Finset.sum_mul, this, zero_mul]
      · intro F hF F' hF' h
        have h1 := hdis F hF; have h2 := hdis F' hF'
        have h : E' ∪ F = E' ∪ F' := h
        calc F = (E' ∪ F) \ E' := (Finset.union_sdiff_cancel_left h1).symm
          _ = (E' ∪ F') \ E' := by rw [h]
          _ = F' := Finset.union_sdiff_cancel_left h2
    · intro h; exact absurd (Finset.mem_powerset_self T) h
  · intro E E'
    simp only [Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨E \ E', Finset.sdiff_subset_sdiff h1 le_rfl, Finset.union_sdiff_of_subset h2⟩, h2.trans h1⟩
    · rintro ⟨⟨F, hF, rfl⟩, h⟩
      exact ⟨Finset.union_subset h (hF.trans Finset.sdiff_subset), Finset.subset_union_left⟩

variable {o : Bar l}

theorem sol_iff {E : Finset (Bar l × Bar l)} (hE : E ⊆ pairs l) {v : Co l → ℤ} :
    Sol (Cs l E) (o, false) v ↔ (Valid v ∧ v (o, false) = 0) ∧ E ⊆ Tv v := by
  constructor
  · intro h
    refine ⟨⟨fun c hc => h.2 c (Finset.mem_union_left _ hc), h.1⟩, fun ⟨B, B'⟩ hp => ?_⟩
    have h1 := h.2 ((B, false), (B', true), 0) (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨_, hp, by simp [tcons]⟩))
    have h2 := h.2 ((B', false), (B, true), 0) (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨_, hp, by simp [tcons]⟩))
    exact mem_Tv.2 ⟨(Finset.mem_filter.1 (hE hp)).2, by simpa using h1, by simpa using h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h2, fun c hc => ?_⟩
    rcases Finset.mem_union.1 hc with hc | hc
    · exact h1 c hc
    · obtain ⟨⟨B, B'⟩, he, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨_, h4, h5⟩ := mem_Tv.1 (h3 he)
      simp only [tcons, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simpa using h4
      · simpa using h5

open Classical in
/-- The weight `g` on the endpoint choices that give a connected shape. -/
noncomputable def full (l : List ℕ) (o : Bar l) (g : (Co l → ℤ) → ℤ) : (Co l → ℤ) → ℤ :=
  fun v => if (Valid v ∧ v (o, false) = 0) ∧ ConnB (Tv v) then g v else 0

theorem full_eq (g : (Co l → ℤ) → ℤ) (v : Co l → ℤ) :
    full l o g v = ∑ E ∈ (pairs l).powerset, cE E * ind (Cs l E) (o, false) g v := by
  classical
  by_cases h : Valid v ∧ v (o, false) = 0
  · have e : ∀ E ∈ (pairs l).powerset, cE E * ind (Cs l E) (o, false) g v
        = if E ⊆ Tv v then cE E * g v else 0 := fun E hE => by
      unfold ind
      rw [if_congr (sol_iff (Finset.mem_powerset.1 hE)) rfl rfl]
      by_cases h' : E ⊆ Tv v
      · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩]
      · rw [ite_eq_right h', ite_eq_right fun a => h' a.2, mul_zero]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
    have e2 : (pairs l).powerset.filter (· ⊆ Tv v) = (Tv v).powerset := by
      ext E; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun a => a.2, fun a => ⟨a.trans (Finset.filter_subset _ _), a⟩⟩
    rw [e2, ← Finset.sum_mul]
    have := moebius (fun E' : Finset (Bar l × Bar l) => if ConnB E' then (1 : ℤ) else 0) (Tv v)
    unfold cE full
    rw [this]
    by_cases hc : ConnB (Tv v)
    · rw [ite_eq_left ⟨h, hc⟩, ite_eq_left hc, one_mul]
    · rw [ite_eq_right fun a => hc a.2, ite_eq_right hc, zero_mul]
  · rw [full, ite_eq_right fun a => h a.1]
    refine (Finset.sum_eq_zero fun E hE => ?_).symm
    rw [ind, ite_eq_right fun a => h ((sol_iff (Finset.mem_powerset.1 hE)).1 a).1, mul_zero]

section Shape
variable (hne : l ≠ []) (hpos : ∀ a ∈ l, 1 ≤ a) (ho : IsO o)
include hne hpos ho

theorem sup_full (g : (Co l → ℤ) → ℤ) : Sup sizeC (full l o g) := by
  classical
  have h : ∀ v, full l o g v ≠ 0 → (Valid v ∧ v (o, false) = 0) ∧ ConnB (Tv v) := fun v hv => by
    by_contra hc; exact hv (ite_eq_right hc)
  refine ⟨fun v hv => by rw [← card_toS (h v hv).1.1]; positivity, fun n => ?_⟩
  have hfin : (Subtype.val '' {S : {S : Finset Cell // Shape S l} | S.1.card = n}).Finite :=
    (graded_shape l n).image _
  have hinj : Set.InjOn (toS (l := l)) {v | full l o g v ≠ 0 ∧ sizeC v = n} := by
    intro v hv w hw e
    exact toS_inj (h v hv.1).1.1 (h w hw.1).1.1 e
  refine Set.Finite.of_finite_image (hfin.subset ?_) hinj
  rintro S ⟨v, ⟨h1, h2⟩, h3⟩
  have h1 := h v h1
  have hc := card_toS h1.1.1
  refine ⟨⟨S, h3 ▸ toS_shape h1.1.1 hne hpos ho h1.1.2 h1.2⟩, ?_, rfl⟩
  change S.card = n
  rw [← h3]; omega

/-- The systems that occur have finitely many solutions of each size. -/
theorem sup_ind {E : Finset (Bar l × Bar l)} (hE : E ⊆ pairs l) (hc : ConnB E)
    (g : (Co l → ℤ) → ℤ) : Sup sizeC (ind (Cs l E) (o, false) g) := by
  classical
  refine (sup_full hne hpos ho fun _ => 1).of_imp fun v hv => ?_
  have h : Sol (Cs l E) (o, false) v := by by_contra h; exact hv (ite_eq_right h)
  obtain ⟨h1, h2⟩ := (sol_iff hE).1 h
  rw [full, ite_eq_left ⟨h1, hc.mono h2⟩]; exact one_ne_zero

theorem M_eq_Sr {f : Finset Cell → ℤ} {g : (Co l → ℤ) → ℤ} (hfg : ∀ v, Valid v → f (toS v) = g v) :
    M l f = Sr sizeC (full l o g) := by
  classical
  have ap : ∀ v, ((coEquiv hne hpos ho) v).1 = toS v.1 := fun v => rfl
  have hgr : Graded fun v : {v : Co l → ℤ // (Valid v ∧ v (o, false) = 0) ∧ ConnB (Tv v)} =>
      (toS v.1).card := by
    have := (graded_shape l).comp_injective (coEquiv hne hpos ho).injective
    simpa only [ap] using this
  have e : GF (fun v : {v : Co l → ℤ // (Valid v ∧ v (o, false) = 0) ∧ ConnB (Tv v)} =>
      (toS v.1).card) (fun v => f (toS v.1)) = M l f := by
    unfold M
    exact GF_equiv hgr (coEquiv hne hpos ho) (fun v => by rw [ap]) fun v => by rw [ap]
  rw [← e]
  ext n
  rw [coeff_GF, coeff_Sr n (F := (fib (fun v : {v : Co l → ℤ // (Valid v ∧ v (o, false) = 0) ∧
    ConnB (Tv v)} => (toS v.1).card) n).image Subtype.val)]
  · rw [Finset.sum_image fun a _ b _ h => Subtype.ext h]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [mem_fib hgr] at hv
    have := card_toS v.2.1.1
    rw [ite_eq_left (by omega), full, ite_eq_left v.2, hfg _ v.2.1.1]
  · intro v h1 h2
    have h : (Valid v ∧ v (o, false) = 0) ∧ ConnB (Tv v) := by
      by_contra hc; exact h1 (ite_eq_right hc)
    refine Finset.mem_image.2 ⟨⟨v, h⟩, (mem_fib hgr).2 ?_, rfl⟩
    have := card_toS h.1.1; simp only; omega

/-- **The moments of a shape**, as a signed sum over the sets of contacts that join all bars. -/
theorem M_eq_sum {f : Finset Cell → ℤ} {g : (Co l → ℤ) → ℤ} (hfg : ∀ v, Valid v → f (toS v) = g v) :
    M l f = ∑ E ∈ (pairs l).powerset, C (cE E) * Sr sizeC (ind (Cs l E) (o, false) g) := by
  classical
  rw [M_eq_Sr hne hpos ho hfg]
  have key : ∀ s ⊆ (pairs l).powerset,
      Sup sizeC (fun v => ∑ E ∈ s, cE E * ind (Cs l E) (o, false) g v) ∧
      Sr sizeC (fun v => ∑ E ∈ s, cE E * ind (Cs l E) (o, false) g v)
        = ∑ E ∈ s, C (cE E) * Sr sizeC (ind (Cs l E) (o, false) g) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have : Sup sizeC (fun _ : Co l → ℤ => 0) := ⟨fun _ h => absurd rfl h, fun n => by simp⟩
      refine ⟨by simpa using this, ?_⟩
      ext n; simp [coeff_Sr n (s := sizeC) (φ := fun _ : Co l → ℤ => 0) (F := ∅) fun _ h => absurd rfl h]
    | insert E s hEs ih =>
      intro hs
      obtain ⟨i1, i2⟩ := ih fun x hx => hs (Finset.mem_insert_of_mem hx)
      have hE := Finset.mem_powerset.1 (hs (Finset.mem_insert_self E s))
      simp only [Finset.sum_insert hEs]
      by_cases hc : ConnB E
      · have h1 := sup_ind hne hpos ho hE hc g
        have h2 : Sup sizeC (fun v => cE E * ind (Cs l E) (o, false) g v) :=
          h1.of_imp fun v hv => right_ne_zero_of_mul hv
        exact ⟨h2.add i1, by rw [Sr_add h2 i1, Sr_mul _ h1, i2]⟩
      · simp only [cE_eq_zero hc, zero_mul, map_zero, zero_add]
        exact ⟨i1, i2⟩
  have e : full l o g = fun v => ∑ E ∈ (pairs l).powerset, cE E * ind (Cs l E) (o, false) g v :=
    funext fun v => full_eq g v
  rw [e, (key _ le_rfl).2]

end Shape
end Gaps
