/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalScore

/-! # Posterior limits under joint changes of design and score -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}

variable {α : Type*} {L : Filter α} {n : α → ℕ} {g : ℝ → ℝ} {z : ℝ}

theorem continuous_normal (hg : Measurable g) (hb : ∀ u, |g u| ≤ 1 + u ^ 2) :
    Continuous (fun z => ∫ u, g u ∂gaussianReal z 1) := by
  have hh : Continuous fun y => ∫ u, g u * LogScale.kernel y u := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    let M := |z| + 1
    have he := (LogScale.integrable_envelope (half_pos curvature_pos) M).add (envelope_power M 2)
    refine continuousAt_of_dominated (F := fun y u => g u * LogScale.kernel y u)
      ?_ ?_ he ?_
    · exact Eventually.of_forall fun y =>
        (hg.mul (LogScale.continuous_kernel y).measurable).aestronglyMeasurable
    · filter_upwards [(continuous_abs.tendsto z).eventually
        (ge_mem_nhds (show |z| < M by unfold M; linarith))] with y hy
      filter_upwards with u
      rw [Real.norm_eq_abs, abs_mul, Pi.add_apply, ← one_add_mul]
      exact mul_le_mul (hb u) (kernel_envelope hy u) (abs_nonneg _) (by positivity)
    · filter_upwards with u
      unfold LogScale.kernel
      fun_prop
  refine (hh.div continuous_mass (fun y => (mass_pos y).ne')).congr fun y => ?_
  rw [Pi.div_apply, kernel_integral_eq, mul_div_cancel_left₀ _ (mass_pos _).ne']

variable {w : α → ℝ}

theorem evidence_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop) (hz : Tendsto w L (𝓝 z)) :
    Tendsto (fun i => evidence (D (n i)) (w i)) L (𝓝 (mass z)) := by
  let M := |z| + 1
  have he : Tendsto (fun i => evidence (D (n i)) (w i) - mass (w i)) L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := errorConstant M)).div_atTop
      (time_top ht))
    filter_upwards [ht.eventually (eventually_ge_atTop 2),
      hz.abs.eventually (ge_mem_nhds (show |z| < M by unfold M; linarith))] with i hi hw
    exact evidence_bound (hd _) hi hw
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    he.add ((continuous_mass.tendsto z).comp hz)

theorem report_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop) (hz : Tendsto w L (𝓝 z))
    (hg : Measurable g) (hb : ∀ u, |g u| ≤ 1 + u ^ 2) :
    Tendsto (fun i => report (D (n i)) (w i) g) L (𝓝 (∫ u, g u ∂gaussianReal z 1)) := by
  let M := |z| + 1
  have he : Tendsto (fun i => report (D (n i)) (w i) g - ∫ u, g u ∂gaussianReal (w i) 1)
      L (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds
      (x := 2 * (3 + M ^ 2) * errorConstant M)).div_atTop (time_top ht))
    filter_upwards [ht.eventually (eventually_ge_atTop 2),
      hz.abs.eventually (ge_mem_nhds (show |z| < M by unfold M; linarith)),
      (time_top ht).eventually (eventually_ge_atTop (2 * errorConstant M))] with i hi hw hm
    exact report_bound (hd _) hi hw hm hg hb
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
    he.add (((continuous_normal hg hb).tendsto z).comp hz)

theorem square_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    {a : (i : α) → Fin (n i) → Bool}
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z)) :
    Tendsto (fun i => time (D (n i)) * ProductModel.directCost (likelihood (D (n i)) (a i)))
      L (𝓝 (1 + z ^ 2)) := by
  simp_rw [← square_eq, ← normal_second]
  exact report_tendsto hd ht hz (by fun_prop) fun u => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_left zero_le_one

/-- Every measurable report of at most quadratic growth, including
indicators with discontinuities, has a random Gaussian posterior limit. -/
theorem direct_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Measurable g) (hb : ∀ u, |g u| ≤ 1 + u ^ 2) :
    TendstoInDistribution (fun n ω => report (D n) (statistic D Y n ω) g)
      atTop (fun z => ∫ u, g u ∂gaussianReal z 1) (fun _ => P) (gaussianReal 0 1) := by
  refine (tight hx).limit (clt hx hd ht) ?_ (continuous_normal hg hb) fun z => ?_
  · intro n
    exact ((measurable_of_finite fun a => report (D n) (tilt (D n) a) g).comp
      (hx n).joint_law.measurable).aemeasurable
  exact report_tendsto hd (n := Prod.fst) (ht.comp (atStatistic.fst P _ _ _))
    (atStatistic.stat P _ _ _) hg hb

/-- A single high-confidence event works for all reports simultaneously.
In particular, one may select a report in response to the observed data. -/
theorem uniform_report (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ n in atTop, P.real {ω | ¬ ∀ g : ℝ → ℝ, Measurable g →
      (∀ u, |g u| ≤ 1 + u ^ 2) →
      |report (D n) (statistic D Y n ω) g - ∫ u, g u ∂gaussianReal (statistic D Y n ω) 1| ≤
        C / time (D n)} ≤ ε := by
  obtain ⟨K, hk, he⟩ := tight hx ε hε
  obtain ⟨M, hM⟩ := hk.isBounded.exists_norm_le
  refine ⟨2 * (3 + M ^ 2) * errorConstant M, ?_⟩
  filter_upwards [he, ht.eventually (eventually_ge_atTop 2),
    (time_top (n := id) ht).eventually (eventually_ge_atTop (2 * errorConstant M))] with
    n hn hs hm
  refine (measureReal_mono ?_).trans hn
  intro ω hω hw
  exact hω fun _ hg hb => report_bound (hd n) hs (hM _ hw) hm hg hb

end Rati.SLT.DiscountProbe.Local
