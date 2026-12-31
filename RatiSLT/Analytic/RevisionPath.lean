/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.TurnoverSupport

/-!
# Recurrent revision costs on sparse calendars

Weak limits with positive density force a pathwise two-date
inequality when finite permutations make vanishing changes. Apply it
both to equal dates and to a pair of budget deadlines. This leaves
the choice of each budget and each crossing rule to the realized path.

The proof uses no independence between dates. A strict gap between
two marginal CDF values is enough.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {Ω X E : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace E]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure E} [IsProbabilityMeasure Q] {Y : ℕ → (ℕ → X) → ℝ} {Z : E → ℝ}
  {r t : ℕ → ℕ} {u v : ℝ}

namespace Straddle

/-- Asymptotic invariance suffices, including for cumulative accounts
that retain a permanent change of finitely many initial increments. -/
def Stable (Y : ℕ → (ℕ → X) → ℝ) :=
  ∀ (e : Equiv.Perm ℕ) (k), Stream.FixesTail e k → ∀ ω,
    Tendsto (fun n => Y n (ω ∘ e) - Y n ω) atTop (𝓝 0)

theorem cdf (ht : TendstoInDistribution Y atTop Z (fun _ => Stream.law q) Q)
    (h : PositiveDensity (Q.map Z)) (v : ℝ) :
    Tendsto (fun n => (Stream.law q).real {ω | Y n ω ≤ v}) atTop
      (𝓝 ((Q.map Z).real (Iic v))) := by
  have hw := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto
    (E := Iic v) (by rw [frontier_Iic]; exact h.no_atoms (measure_singleton _))
  change Tendsto (fun n => (Stream.law q).map (Y n) (Iic v)) atTop
    (𝓝 (Q.map Z (Iic v))) at hw
  have := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable_limit).mpr
    (inferInstance : IsProbabilityMeasure Q)
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hw).congr fun n => ?_
  simp only [comp_apply,Measure.map_apply_of_aemeasurable
    (ht.forall_aemeasurable n) measurableSet_Iic]
  rfl

/-- A joint event with positive inner probability regardless of the
dependence between the two dates. -/
theorem pair (ht : TendstoInDistribution Y atTop Z (fun _ => Stream.law q) Q)
    (h : PositiveDensity (Q.map Z)) (hr : Tendsto r atTop atTop) (hs : Tendsto t atTop atTop)
    (hu : 0 ≤ u) (hv : u < v) :
    ∃ δ : ℝ, δ < 1 ∧ ∀ᶠ n in atTop,
      (Stream.law q).real {ω | ¬ (Y (r n) ω ≤ v ∧ u < Y (t n) ω)} ≤ δ := by
  have := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable_limit).mpr
    (inferInstance : IsProbabilityMeasure Q)
  have hh : (Q.map Z).real (Iic u) < (Q.map Z).real (Iic v) := by
    rw [← sub_pos,← measureReal_sdiff (Iic_subset_Iic.mpr hv.le) measurableSet_Iic,
      Iic_sdiff_Iic]
    exact ENNReal.toReal_pos (lt_of_lt_of_le (h.pos hu hv)
      (measure_mono Ioo_subset_Ioc_self)).ne' (measure_ne_top _ _)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (show
    1 - (Q.map Z).real (Iic v) + (Q.map Z).real (Iic u) < 1 by linarith)
  refine ⟨δ,hδ',?_⟩
  have he := (((cdf ht h v).comp hr).const_sub 1).add ((cdf ht h u).comp hs)
  filter_upwards [he.eventually_le_const hδ] with n hn
  let A := Y (r n) ⁻¹' Iic v
  let B := Y (t n) ⁻¹' Iic u
  have hA : NullMeasurableSet A (Stream.law q) :=
    (ht.forall_aemeasurable _).nullMeasurableSet_preimage measurableSet_Iic
  refine le_trans (measureReal_mono (s₂ := Aᶜ ∪ B) ?_) ?_
  · intro ω hω
    by_cases he : Y (r n) ω ≤ v
    · exact .inr (le_of_not_gt fun hu => hω ⟨he,hu⟩)
    exact .inl he
  · refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_compl₀ hA,probReal_univ]
    exact hn

theorem visits (ht : TendstoInDistribution Y atTop Z (fun _ => Stream.law q) Q)
    (h : PositiveDensity (Q.map Z)) (hy : Stable Y)
    (hr : Tendsto r atTop atTop) (hs : Tendsto t atTop atTop)
    (hu : 0 ≤ u) (hv : u < v) :
    ∀ᵐ ω ∂Stream.law q, ∃ᶠ n in atTop, Y (r n) ω < v ∧ u < Y (t n) ω := by
  let G := {ω | ∃ a b : ℝ, u < a ∧ b < v ∧
    (∃ᶠ n in atTop, Y (r n) ω ≤ b ∧ a < Y (t n) ω)}
  have hi : ∀ (e : Equiv.Perm ℕ) (k), Stream.FixesTail e k → ∀ ω ∈ Gᶜ, ω ∘ e ∈ Gᶜ := by
    rintro e k he ω hω ⟨a,b,ha,hb,hf⟩
    obtain ⟨x,hx,hx'⟩ := exists_between ha
    obtain ⟨y,hy',hy''⟩ := exists_between hb
    have h₁ := ((hy e k he ω).comp hr).eventually_const_lt (sub_neg.mpr hy')
    have h₂ := ((hy e k he ω).comp hs).eventually_lt_const (sub_pos.mpr hx')
    apply hω
    refine ⟨x,y,hx,hy'',(hf.and_eventually (h₁.and h₂)).mono ?_⟩
    rintro n ⟨⟨hb',ha'⟩,hu',hv'⟩
    simp only [comp_apply] at hu' hv'
    exact ⟨by linarith,by linarith⟩
  obtain ⟨a,ha,ha'⟩ := exists_between hv
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  obtain ⟨δ,hδ,hp⟩ := pair ht h hr hs (hu.trans ha.le) hb
  have hz : Stream.law q Gᶜ = 0 := by
    apply (Stream.zero_one _ _ hi).resolve_right
    intro hone
    let S (k : ℕ) := {ω | ∀ n ≥ k, ¬ (Y (r n) ω ≤ b ∧ a < Y (t n) ω)}
    have hm : Monotone S := fun _ _ h _ hw n hn => hw n (h.trans hn)
    have hsub : Gᶜ ⊆ ⋃ k, S k := by
      intro ω hω
      have he : ¬ ∃ᶠ n in atTop, Y (r n) ω ≤ b ∧ a < Y (t n) ω :=
        fun hf => hω ⟨a,b,ha,hb',hf⟩
      exact mem_iUnion.mpr (eventually_atTop.mp (not_frequently.mp he))
    have hw := measure_mono (μ := Stream.law q) hsub
    rw [hone,hm.measure_iUnion] at hw
    refine (ENNReal.ofReal_lt_one.mpr hδ).not_ge (hw.trans (iSup_le fun k => ?_))
    obtain ⟨n,hn,hk⟩ := (hp.and (eventually_ge_atTop k)).exists
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    exact (measureReal_mono (s₁ := S k) (s₂ := {ω | ¬ (Y (r n) ω ≤ b ∧ a < Y (t n) ω)})
      (fun _ hw => hw n hk)).trans hn
  have hg : ∀ᵐ ω ∂Stream.law q, ω ∈ G := by rw [ae_iff]; exact hz
  filter_upwards [hg] with ω ⟨x,y,hx,hy,hf⟩
  exact hf.mono fun _ he => ⟨he.1.trans_lt hy,hx.trans he.2⟩

theorem simultaneous (ht : TendstoInDistribution Y atTop Z (fun _ => Stream.law q) Q)
    (h : PositiveDensity (Q.map Z)) (hy : Stable Y)
    (hr : Tendsto r atTop atTop) (hs : Tendsto t atTop atTop) :
    ∀ᵐ ω ∂Stream.law q, ∀ u v : ℝ, 0 ≤ u → u < v →
      ∃ᶠ n in atTop, Y (r n) ω < v ∧ u < Y (t n) ω := by
  have he : ∀ᵐ ω ∂Stream.law q, ∀ x y : ℚ, 0 ≤ (x:ℝ) → (x:ℝ) < y →
      ∃ᶠ n in atTop, Y (r n) ω < y ∧ x < Y (t n) ω :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hx =>
      ae_all_iff.mpr fun hxy => visits ht h hy hr hs hx hxy
  filter_upwards [he] with ω hω u v hu hv
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn hv
  obtain ⟨y,hy,hy'⟩ := exists_rat_btwn hx'
  exact (hω x y (hu.trans hx.le) hy).mono fun _ h => ⟨h.1.trans hy',hx.trans h.2⟩

/-- The exact finite cluster set and arbitrarily late unbounded
excursions. This also covers the endpoint zero. -/
theorem trace {f : ℕ → ℝ} (hn : ∀ᶠ n in atTop, 0 ≤ f n)
    (h : ∀ u v : ℝ, 0 ≤ u → u < v → ∃ᶠ n in atTop, f n ∈ Ioo u v) :
    (∀ z, MapClusterPt z atTop f ↔ 0 ≤ z) ∧ (∀ K, ∃ᶠ n in atTop, K < f n) := by
  refine ⟨fun z => ⟨?_,?_⟩,fun K => ?_⟩
  · intro hz
    by_contra! hz'
    obtain ⟨n,h₁,h₂⟩ := ((hz.frequently (gt_mem_nhds hz')).and_eventually hn).exists
    exact h₁.not_ge h₂
  · intro hz
    rw [mapClusterPt_iff_frequently]
    intro A hA
    obtain ⟨l,r,⟨hl,hr⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
    exact (h z r hz hr).mono fun _ he => hs ⟨hl.trans he.1,he.2⟩
  · exact (h (max 0 K) (max 0 K+1) (le_max_left ..) (by linarith)).mono
      fun _ he => (le_max_right ..).trans_lt he.1

end Straddle

open Grid Budget

variable {I : Type*} [Fintype I] [Nonempty I] {D : I → Basin q} {a : I}
  {Xs : ℕ → Ω → X} {β : ℝ} {s : ℕ → ℝ}

omit [IsProbabilityMeasure q] in
/-- Sufficiently late KL increments are exactly unchanged. The
finite discrepancy in total movement vanishes on normalization. -/
theorem turnover_stable (D : I → Basin q) (hβ : 0 < β) :
    Straddle.Stable (turnover D β Stream.obs) := by
  intro e k he ω
  have hu (n) (hn : k ≤ n) : law D β Stream.obs n (ω ∘ e) = law D β Stream.obs n ω :=
    congrArg posterior (Stream.energies (fun _ => D) (fun _ => β) n e
      (fun j hj => he j (hn.trans hj)) _ _ (fun _ _ => rfl))
  have hh (n) (hn : k ≤ n) : change D β Stream.obs n (ω ∘ e) =
      change D β Stream.obs n ω := by rw [change,hu n hn,hu _ (Nat.le.step hn)]; rfl
  have hw (n) (hn : k ≤ n) :
      movement D β Stream.obs n (ω ∘ e) - movement D β Stream.obs n ω =
        movement D β Stream.obs k (ω ∘ e) - movement D β Stream.obs k ω := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      simp only [movement,Finset.sum_range_succ,hh n hn,add_sub_add_right_eq_sub]
      exact ih
  have ht : Tendsto (fun n : ℕ => β * √n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hβ
  refine (tendsto_const_nhds (x := movement D β Stream.obs k (ω ∘ e) -
    movement D β Stream.obs k ω) |>.div_atTop ht).congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [turnover,turnover,← sub_div,hw n hn]

omit [IsProbabilityMeasure P]

theorem turnover_straddles (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hr : Tendsto r atTop atTop) (hs : Tendsto t atTop atTop) :
    ∀ᵐ ω ∂P, ∀ u v : ℝ, 0 ≤ u → u < v → ∃ᶠ n in atTop,
      turnover D β Xs (r n) ω < v ∧ u < turnover D β Xs (t n) ω := by
  obtain ⟨ν,hν,_⟩ := revision_limit D a (Stream.iid q) ha hi h₂ hβ
  have hw := Straddle.simultaneous (turnover_of_limit hν (Stream.iid q) ha hi h₂ hβ)
    (turnover_positive_density hν hi h₂ hc) (turnover_stable D hβ) hr hs
  exact (Stream.preserving hiid).quasiMeasurePreserving.ae hw

/-- One fixed, arbitrarily sparse diverging calendar. The trace
holds simultaneously for every finite level on almost every path. -/
theorem turnover_trace (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hr : Tendsto r atTop atTop) :
    ∀ᵐ ω ∂P, (∀ z, MapClusterPt z atTop (fun n => turnover D β Xs (r n) ω) ↔ 0 ≤ z) ∧
      ∀ K, ∃ᶠ n in atTop, K < turnover D β Xs (r n) ω := by
  filter_upwards [turnover_straddles D a hiid ha hi h₂ hβ hc hr hr] with ω hw
  exact Straddle.trace (.of_forall fun _ => turnover_nonneg D Xs hβ _ _)
    (fun _ _ hu hv => (hw _ _ hu hv).mono fun _ h => ⟨h.2,h.1⟩)

/-- Any choice made on the realized path between first arrival and
strict settlement. There is no measurability assumption. -/
def Between (F B : ℕ → ℝ) (τ : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ H, Passage.Bracket 0 (fun k => F k - B n) H →
    τ n ∈ Icc (Passage.first 0 (fun k => F k - B n))
      (Passage.permanent 0 (fun k => F k - B n))

theorem Between.of_choice (F B : ℕ → ℝ) (C : ℕ → Passage.Choice 0) :
    Between F B (fun n => (C n).date (fun k => F k - B n)) :=
  .of_forall fun n _ h => (C n).between h

theorem inside {F : ℕ → ℝ} (hm : Monotone F) {n τ : ℕ} {b x y : ℝ}
    (hn : 0 < s n) (hx : 0 < x) (hy : y < v)
    (h₁ : F (date s x n) < b) (h₂ : b < F (date s y n))
    (hh : ∀ H, Passage.Bracket 0 (fun k => F k - b) H →
      τ ∈ Icc (Passage.first 0 (fun k => F k - b)) (Passage.permanent 0 (fun k => F k - b))) :
    (τ : ℝ) / s n ^ 2 ∈ Ioo x v := by
  let f k := F k - b
  have hb : Passage.Bracket 0 f (date s y n) := Passage.bracket
    (sub_neg.mpr ((hm (Nat.zero_le _)).trans_lt h₁)) fun k hk => sub_pos.mpr (h₂.trans_le (hm hk))
  obtain ⟨hl,hr⟩ := hh _ hb
  have hl' : date s x n < τ := by
    by_contra! h
    exact (sub_neg.mpr ((hm (hl.trans h)).trans_lt h₁)).not_ge hb.reached
  have hp : 0 < date s y n := hb.pos.trans_le (hb.ordered.trans hb.bounded)
  have hy' : 0 < y * s n^2 := Nat.pos_of_floor_pos hp
  constructor
  · rw [lt_div_iff₀ (by positivity),← Nat.floor_lt (by positivity)]
    exact hl'
  · have hu : (τ:ℝ) ≤ y * s n^2 := (Nat.le_floor_iff hy'.le).mp (hr.trans hb.bounded)
    exact ((div_le_iff₀ (by positivity)).mpr hu).trans_lt hy

/-- A deterministic inversion lemma. The lower threshold on late
spending is strictly smaller than the upper threshold on early
spending. This is why two marginal limits suffice. -/
theorem deadline {F B : ℕ → ℝ} {τ : ℕ → ℕ} {d x y : ℝ} (hm : Monotone F)
    (hs : Tendsto s atTop atTop) (hβ : 0 < β) (hd : 0 < d)
    (hB : Tendsto (fun n => B n / (β * s n)) atTop (𝓝 d)) (hτ : Between F B τ)
    (hx : 0 < x) (hy : x < y) (hv : y < v)
    (hf : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ᶠ n in atTop,
      F (date s x n) / (β * √(date s x n)) < b ∧
      a < F (date s y n) / (β * √(date s y n))) :
    ∃ᶠ n in atTop, (τ n : ℝ) / s n ^ 2 ∈ Ioo x v := by
  have hy' := hx.trans hy
  have hxy : d / √y < d / √x :=
    div_lt_div_of_pos_left hd (by positivity) (sqrt_lt_sqrt hx.le hy)
  obtain ⟨a,ha,ha'⟩ := exists_between hxy
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  have h₁ := ((calendar hs hx.le).mul_const b).eventually_lt hB
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity)).mp hb'))
  have h₂ := hB.eventually_lt ((calendar hs hy'.le).mul_const a)
    (((div_lt_iff₀ (by positivity)).mp ha).trans_eq (mul_comm _ _))
  have hp : 0 ≤ a := le_trans (by positivity) ha.le
  refine ((hf a b hp hb).and_eventually
    (h₁.and (h₂.and ((hs.eventually_gt_atTop 0).and
      (((date_large hs hx).eventually_gt_atTop 0).and
        (((date_large hs hy').eventually_gt_atTop 0).and hτ)))))).mono ?_
  rintro n ⟨⟨hk,hl⟩,hb₁,hb₂,hn,hr,ht,hc⟩
  have eq (k : ℕ) (h : 0 < k) :
      √k / s n * (F k / (β * √k)) = F k / (β * s n) := by field_simp
  have hr' := (mul_lt_mul_of_pos_left hk (by positivity : 0 < √(date s x n) / s n)).trans hb₁
  have ht' := hb₂.trans (mul_lt_mul_of_pos_left hl (by positivity : 0 < √(date s y n) / s n))
  rw [eq _ hr,div_lt_div_iff_of_pos_right (by positivity)] at hr'
  rw [eq _ ht,div_lt_div_iff_of_pos_right (by positivity)] at ht'
  exact inside hm hn hx hv hr' ht' hc

/-- One event for *all* positive limiting budget levels, all paths
of asymptotically proportional budgets, and all choices between
arrival and settlement. Only the scale calendar s is fixed in
advance. In particular zero, every positive duration, and arbitrarily
large durations recur. -/
theorem budget_trace (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hs : Tendsto s atTop atTop) :
    ∀ᵐ ω ∂P, ∀ (d : ℝ), 0 < d → ∀ (B : ℕ → ℝ) (τ : ℕ → ℕ),
      Tendsto (fun n => B n / (β * s n)) atTop (𝓝 d) →
      Between (fun k => movement D β Xs k ω) B τ →
      (∀ z, MapClusterPt z atTop (fun n => (τ n : ℝ) / s n ^ 2) ↔ 0 ≤ z) ∧
        ∀ K, ∃ᶠ n in atTop, K < (τ n : ℝ) / s n ^ 2 := by
  have h : ∀ᵐ ω ∂P, ∀ x y : ℚ, 0 < (x:ℝ) → 0 < (y:ℝ) →
      ∀ u v : ℝ, 0 ≤ u → u < v → ∃ᶠ n in atTop,
        turnover D β Xs (date s x n) ω < v ∧ u < turnover D β Xs (date s y n) ω :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun _ => ae_all_iff.mpr fun hx =>
      ae_all_iff.mpr fun hy => turnover_straddles D a hiid ha hi h₂ hβ hc
        (date_large hs hx) (date_large hs hy)
  filter_upwards [h] with ω hω d hd B τ hB hτ
  refine Straddle.trace (.of_forall fun _ => by positivity) ?_
  intro u v hu hv
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn hv
  obtain ⟨y,hy,hy'⟩ := exists_rat_btwn hx'
  have hp := hu.trans_lt hx
  have hw := deadline (movement_mono D β Xs ω) hs hβ hd hB hτ hp hy hy'
    (hω x y hp (hp.trans hy))
  exact hw.mono fun _ hh => ⟨hx.trans hh.1,hh.2⟩

end Rati.SLT.Phase.Basin.Ensemble
