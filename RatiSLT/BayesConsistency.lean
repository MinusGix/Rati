/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReportRisk
import Rati.Learning.SampleVariance

/-! # When the true posterior learns a bounded decision

An estimator consistent in sampling probability at almost every
truth suffices. After clipping it to the range bound, bounded
convergence and posterior optimality give vanishing Bayes risk.
Conversely the posterior report is then consistent at every atom.
There is no coupling assumption on observations at different stages.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {π : Measure W} [IsProbabilityMeasure π]
    {g : W → ℝ}
variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : ∀ i, LawFamily W (A i)}
    {R : Rule A ℝ}

/-- Mean squared loss of the posterior mean tends to zero, with
both the parameter and the data integrated out. -/
def VanishingRisk (P : ∀ i, LawFamily W (A i)) (π : Measure W) (g : W → ℝ) : Prop :=
  Tendsto (fun i => (P i).bayesLoss π g) atTop (𝓝 0)

private theorem riskAt_limit {M : ℝ} (hM : 0 ≤ M)
    (hr : ∀ i a, |R i a| ≤ M) {w : W} (hw : |g w| ≤ M)
    (he : ∀ ε > 0, Tendsto
      (fun i => ((P i).law w).chance (fun a => ε ≤ dist (R i a) (g w))) atTop (𝓝 0)) :
    Tendsto (fun i => (P i).riskAt g (R i) w) atTop (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let ε := Real.sqrt (δ/2)
  have hp : 0 < ε := Real.sqrt_pos.2 (half_pos hδ)
  have ht := (he ε hp).mul_const ((2 * M) ^ 2)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hδ))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((P i).riskAt_nonneg _ _ _)]
  refine lt_of_le_of_lt (b := δ/2 +
    ((P i).law w).chance (fun a => ε ≤ dist (R i a) (g w)) * (2 * M) ^ 2)
      ?_ (by linarith only [hi])
  rw [ProbDist.chance, ← ProbDist.expect_mul_const,
    ← ((P i).law w).expect_const (δ/2), ← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro a
  split
  · have hb : |R i a - g w| ≤ |2 * M| := by
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * M), two_mul]
      exact (abs_sub _ _).trans (add_le_add (hr i a) hw)
    linarith only [sq_le_sq.mpr hb, hδ]
  rename_i hn
  rw [Real.dist_eq] at hn
  simpa only [zero_mul, add_zero, sq_abs, ε, Real.sq_sqrt (half_pos hδ).le]
    using pow_le_pow_left₀ (abs_nonneg _) (lt_of_not_ge hn).le 2

theorem vanishingRisk_of_ae (hg : BoundedReport g)
    (he : ∀ᵐ w ∂π, ∀ ε > 0, Tendsto
      (fun i => ((P i).law w).chance (fun a => ε ≤ dist (R i a) (g w))) atTop (𝓝 0)) :
    VanishingRisk P π g := by
  obtain ⟨M, hm, hb⟩ := hg.bound
  have hM : -M ≤ M := neg_le_self hm
  let B : Rule A ℝ := fun i a => (projIcc (-M) M hM (R i a)).val
  have hr : ∀ i a, |B i a| ≤ M := fun i a => abs_le.mpr (projIcc _ _ hM (R i a)).property
  have ht : ∀ᵐ w ∂π, Tendsto (fun i => (P i).riskAt g (B i) w) atTop (𝓝 0) := by
    filter_upwards [he] with w hw
    refine riskAt_limit hm hr (hb w) fun ε hε =>
      squeeze_zero (fun _ => ProbDist.chance_nonneg _ _)
        (fun i => ProbDist.chance_mono _ fun a ha => ha.trans ?_) (hw ε hε)
    rw [Real.dist_eq, Real.dist_eq]
    simpa only [B, projIcc_of_mem hM (show g w ∈ Icc (-M) M from abs_le.mp (hb w))]
      using abs_projIcc_sub_projIcc (c := R i a) (d := g w) hM
  have ha := tendsto_integral_of_dominated_convergence (μ := π) (fun _ => (2 * M) ^ 2)
    (F := fun i => (P i).riskAt g (B i)) (f := fun _ => 0)
    (fun i => ((P i).measurable_riskAt hg.measurable _).aestronglyMeasurable)
    (integrable_const _) (fun i => .of_forall fun w => by
      rw [Real.norm_of_nonneg ((P i).riskAt_nonneg _ _ _)]
      exact (P i).riskAt_le (hr i) (hb w)) ht
  rw [integral_zero] at ha
  exact squeeze_zero (fun i => (P i).bayesLoss_nonneg _ _)
    (fun i => ((P i).bayesLoss_le hg (B i)).trans_eq ((P i).squareLoss_eq π g _)) ha

theorem vanishingRisk_of_consistent (hg : BoundedReport g)
    (hc : Consistent (fun i => (P i).law) g R) : VanishingRisk P π g :=
  vanishingRisk_of_ae (R := R) hg (.of_forall hc)

/-- Fresh posterior draws and the posterior mean have the same
consistency criterion, with a factor two in finite-sample risk. -/
theorem drawRisk_vanishes_iff (hg : BoundedReport g) :
    Tendsto (fun i => PosteriorRisk.drawRisk π univ g (P i).law) atTop (𝓝 0) ↔
      VanishingRisk P π g := by
  have he (i) : PosteriorRisk.drawRisk π univ g (P i).law = 2 * (P i).bayesLoss π g :=
    PosteriorRisk.drawRisk_eq (hg.moments (P i))
  simp_rw [he]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [VanishingRisk] using h.const_mul (2 : ℝ)⁻¹
  simpa only [mul_zero] using Tendsto.const_mul (2 : ℝ) h

variable [MeasurableSingletonClass W] {w : W}

theorem VanishingRisk.at_atom (h : VanishingRisk P π g)
    (hg : BoundedReport g) (hw : 0 < π {w}) :
    Tendsto (fun i => (P i).riskAt g ((P i).posterior π g) w) atTop (𝓝 0) := by
  have hp : 0 < π.real {w} := ENNReal.toReal_pos hw.ne' (measure_ne_top _ _)
  have ht := Tendsto.div_const h (π.real {w})
  rw [zero_div] at ht
  refine squeeze_zero (fun i => (P i).riskAt_nonneg _ _ _) (fun i => (le_div_iff₀ hp).mpr ?_) ht
  rw [mul_comm]
  exact (P i).atom_le_squareLoss hg _ w

theorem VanishingRisk.posterior_consistent (h : VanishingRisk P π g)
    (hg : BoundedReport g) (hw : 0 < π {w}) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun i => ((P i).law w).chance fun a =>
      ε ≤ dist ((P i).posterior π g a) (g w)) atTop (𝓝 0) := by
  have ht := (h.at_atom hg hw).div_const (ε ^ 2)
  rw [zero_div] at ht
  refine squeeze_zero (fun _ => ProbDist.chance_nonneg _ _)
    (fun i => (le_div_iff₀ (by positivity)).mpr ?_) ht
  simp_rw [Real.dist_eq]
  exact ProbDist.chance_sq _ _ hε

theorem VanishingRisk.separates_atoms (h : VanishingRisk P π g) (hg : BoundedReport g)
    {v : W} (hw : 0 < π {w}) (hv : 0 < π {v}) (hn : g w ≠ g v) :
    Tendsto (fun i => 1 - tvDist ((P i).law w) ((P i).law v)) atTop (𝓝 0) := by
  have hd := half_pos (dist_pos.mpr hn)
  have ht := (h.posterior_consistent hg hw _ hd).add (h.posterior_consistent hg hv _ hd)
  rw [add_zero] at ht
  exact squeeze_zero (fun _ => sub_nonneg.mpr (tvDist_le_one _ _))
    (fun i => error_lower (P := fun i => (P i).law) (F := g) (x := w) (y := v)
      (fun i => (P i).posterior π g) i (by linarith)) ht

end Rati.SLT.LawFamily
