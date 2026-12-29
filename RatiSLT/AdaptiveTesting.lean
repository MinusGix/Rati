/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveDecomposition
import Rati.Learning.TwoStateRisk

/-! # Posterior survival and limiting binary Bayes risk

Take the two feedback experiments as the two states of a channel.
The posterior assigned to the second state survives under the
first precisely on the finite-distance histories. The limit of
Rati's two-state risk profile is an integral on those histories.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

variable {π : ProbDist Bool ℝ} {t : ℝ}

def pairChannel (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) (n : ℕ) :
    Channel Bool (Row n) ℝ :=
  ⟨fun b => if b then J.law v n else H.law u n⟩

theorem pair_marginal_pos (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (hp : 0 < π false) (a : Row n) : 0 < (H.pairChannel u J v n).marginal π a := by
  rw [Channel.marginal_apply, Fintype.sum_bool]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (π.nonneg _) (J.law_pos v a).le)
    (mul_pos hp (H.law_pos u a))

def competitor (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (π : ProbDist Bool ℝ) (hp : 0 < π false) (a : Row n) :=
  (H.pairChannel u J v n).posterior π a (pair_marginal_pos H u J v hp a) true

omit [MeasurableSpace Ω] in
theorem competitor_ratio (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (hp : 0 < π false) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.competitor u J v π hp (history X n ω) =
      π true * H.likelihoodRatio u J v X ω n /
        (π true * H.likelihoodRatio u J v X ω n + π false) := by
  rw [competitor, Channel.posterior_apply, Channel.marginal_apply, Fintype.sum_bool]
  simp only [pairChannel, Bool.false_eq_true, ↓reduceIte, likelihoodRatio]
  have := H.law_pos u (history X n ω)
  field_simp

theorem Follows.ae_competitor [IsProbabilityMeasure P] (hx : Follows P H u X)
    (J : ProbePlan) (v : ℝ) (hp : 0 < π false) (hq : 0 < π true) :
    ∀ᵐ ω ∂P, ∃ r ∈ Ico (0 : ℝ) 1,
      Tendsto (fun n => H.competitor u J v π hp (history X n ω)) atTop (𝓝 r) ∧
      (0 < r ↔ Summable (H.hellinger u J v X ω)) := by
  filter_upwards [hx.ae_hellinger_limit J v] with ω he
  obtain ⟨c, hc, ht, hh⟩ := he
  have hn := mul_nonneg hq.le hc
  have hd := add_pos_of_nonneg_of_pos hn hp
  refine ⟨π true * c / (π true * c + π false),
    ⟨div_nonneg hn hd.le, (div_lt_one hd).mpr (lt_add_of_pos_right _ hp)⟩, ?_, ?_⟩
  · simp only [competitor_ratio]
    exact (ht.const_mul _).div ((ht.const_mul _).add_const _) hd.ne'
  rw [← hh, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hq]

/-- The prior on the first state is t. -/
def residualRisk (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v t : ℝ) :=
  ∫ s, min t ((H.densityLimit u J v s).toReal * (1 - t)) ∂H.actionLaw u

theorem pair_risk_integral (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v t : ℝ) (n : ℕ) :
    Channel.TwoState.risk (H.pairChannel u J v n) 1 t =
      ∫ s, min t (H.likelihoodRatio u J v coord s n * (1 - t)) ∂H.actionLaw u := by
  let f (a : Row n) := min t (J.law v n a / H.law u n a * (1 - t))
  change _ = ∫ s, f (history coord n s) ∂H.actionLaw u
  have hx := H.follows_actionLaw u n
  rw [← integral_map hx.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    hx.map_eq, ProbDist.integral_toPMF, ProbDist.expect, Channel.TwoState.risk]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [f, pairChannel, Bool.false_eq_true, ↓reduceIte,
    mul_min_of_nonneg _ _ (H.law_pos u a).le, ← mul_assoc,
    mul_div_cancel₀ _ (H.law_pos u a).ne']

theorem pair_risk_limit (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => Channel.TwoState.risk (H.pairChannel u J v n) 1 t) atTop
      (𝓝 (H.residualRisk u J v t)) := by
  simp only [pair_risk_integral, residualRisk]
  refine tendsto_integral_of_dominated_convergence (fun _ => t) ?_
    (integrable_const _) ?_ ?_
  · intro n
    exact ((measurable_of_finite (fun a => min t (J.law v n a / H.law u n a * (1 - t)))).comp
      (continuous_history n).measurable).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun s => ?_
    rw [Real.norm_of_nonneg (le_min ht.1 (mul_nonneg (likelihoodRatio_pos _ _ _ _ _ _ _).le
      (sub_nonneg.mpr ht.2)))]
    exact min_le_left _ _
  filter_upwards [(H.follows_actionLaw u).ae_likelihoodRatio J v] with s hs
  obtain ⟨c, hc, hh⟩ := hs
  rw [densityLimit_eq hh, ENNReal.toReal_ofReal hc]
  exact tendsto_const_nhds.min (hh.mul_const _)


theorem residualRisk_zero_iff (ht : t ∈ Ioo (0 : ℝ) 1) :
    H.residualRisk u J v t = 0 ↔ H.actionLaw u ⟂ₘ J.actionLaw v := by
  let f (s : Stream) := min t ((H.densityLimit u J v s).toReal * (1 - t))
  have hn (s : Stream) : 0 ≤ f s :=
    le_min ht.1.le (mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ht.2.le))
  have hi : Integrable f (H.actionLaw u) := by
    refine (integrable_const t).mono' ?_ (Eventually.of_forall fun s => ?_)
    · exact (measurable_const.min ((measurable_densityLimit H u J v).ennreal_toReal.mul
        measurable_const)).aestronglyMeasurable
    rw [Real.norm_of_nonneg (hn s)]
    exact min_le_left _ _
  change (∫ s, f s ∂H.actionLaw u) = 0 ↔ _
  rw [actionLaw_singular_iff, integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hi]
  constructor
  · intro h
    filter_upwards [h, (H.follows_actionLaw u).ae_hellinger_limit J v] with s he hs ha
    obtain ⟨c, hc, hl, hh⟩ := hs
    have hp : 0 < f s := by
      unfold f
      rw [densityLimit_eq hl, ENNReal.toReal_ofReal hc]
      exact lt_min ht.1 (mul_pos (hh.mpr ha) (sub_pos.mpr ht.2))
    exact hp.ne' he
  intro h
  filter_upwards [h, (H.follows_actionLaw u).ae_hellinger_zero J v] with s hs hh
  change f s = 0
  unfold f
  simp only [densityLimit_eq (hh.mpr hs), ENNReal.ofReal_zero, ENNReal.toReal_zero,
    zero_mul, min_eq_right ht.1.le]

theorem pair_risk_zero_iff (ht : t ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => Channel.TwoState.risk (H.pairChannel u J v n) 1 t) atTop (𝓝 0) ↔
      H.actionLaw u ⟂ₘ J.actionLaw v := by
  rw [← residualRisk_zero_iff (t := t) ht]
  have h := pair_risk_limit H u J v ⟨ht.1.le, ht.2.le⟩
  exact ⟨fun ht => tendsto_nhds_unique h ht, fun he => he ▸ h⟩

/-- The risk of an experiment that separates the two states outside
an event on which the likelihood ratio settles at a constant. -/
theorem residualRisk_of_ratio {A : Set Stream} {c : ℝ} (hA : MeasurableSet A) (hc : 0 ≤ c)
    (he : ∀ s ∈ A, Tendsto (H.likelihoodRatio u J v coord s) atTop (𝓝 c))
    (hs : ∀ᵐ s ∂H.actionLaw u, s ∉ A → ¬Summable (H.hellinger u J v coord s))
    (ht : 0 ≤ t) :
    H.residualRisk u J v t = (H.actionLaw u).real A * min t (c * (1 - t)) := by
  rw [residualRisk, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [hs, (H.follows_actionLaw u).ae_hellinger_zero J v] with s ha hh
  by_cases h : s ∈ A
  · simp only [Set.indicator_of_mem h, densityLimit_eq (he s h), ENNReal.toReal_ofReal hc]
  simp only [Set.indicator_of_notMem h, densityLimit_eq (hh.mpr (ha h)), ENNReal.ofReal_zero,
    ENNReal.toReal_zero, zero_mul, min_eq_right ht]


theorem Follows.first_action (hx : Follows P H u X) (b : Bool) :
    P.real {ω | X 0 ω = b} = choice (H.pick 0 (fun _ => false) * u) b := by
  let A := {a : Row 1 | a 0 = b}
  have hm := A.toFinite.measurableSet
  change P.real (history X 1 ⁻¹' A) = _
  rw [(hx 1).measureReal_preimage hm.nullMeasurableSet, ← integral_indicator_one hm,
    ProbDist.integral_toPMF, ProbDist.expect, sum_follow (n := 0)]
  have h₀ (a : Row 0) (c : Bool) : follow a c 0 = c :=
    Fin.snoc_last (α := fun _ => Bool) c a
  have hh (a : Row 0) (c : Bool) :
      H.law u 1 (follow a c) = choice (H.pick 0 (fun _ => false) * u) c := by
    rw [law_follow, Subsingleton.elim a (fun _ => false)]
    simp [law_apply, likelihood]
  cases b <;> simp [Set.indicator, A, hh, h₀]

end Rati.SLT.DiscountProbe.ProbePlan
