/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.PanelScores
import Rati.Learning.SurveyLinkUniform
import Rati.Learning.BinaryScore

/-!
# One common randomized question suffices for a population mean

At each stage every person uses the same rule for turning a history
into a single bit. Private coins are independent. Reporters need no
knowledge of their own channel. The receiver uses the link scores
and an affine correction to recover the mean.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Panel BinaryLink LawFamily

variable {W : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {M : HistoryModel W} {n N : ℕ → ℕ} {g : W → ℝ}
    {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

def Common (M : HistoryModel W) (g : W → ℝ) (n : ℕ → ℕ)
    (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) :=
  ∃ (G : ∀ i, Channel (Row (n i)) Bool ℝ) (l R : ℕ → ℝ),
    Experiments.Uniform (fun i μ => receive (K i) (fun _ => ())
      (fun _ => (M.panel.law (n i) μ).bind (G i).kernel))
      (populationMean g) (fun i => recover (K i) (l i) (R i))

omit [MetricSpace W] [CompactSpace W] [BorelSpace W] in
theorem Common.sent (h : Common M g n K) :
    Survey.Sent M.panel (populationMean g) n (fun _ => Unit) K := by
  obtain ⟨G, l, R, h⟩ := h
  exact ⟨fun i _ => G i, fun _ _ => (), fun i => recover (K i) (l i) (R i), h.consistent⟩

theorem common_uniform (hc : M.ContinuousRows) (hg : Continuous g)
    (h : IdentifiedAlong M.panel (populationMean g) n)
    (hs : Tendsto (fun i => total (K i)) atTop atTop) : Common M g n K := by
  let J (i : ℕ) := Channel (Row (n i)) Bool ℝ × ℝ × ℝ
  let _ : ∀ i, Nonempty (J i) := fun _ => ⟨Channel.ofDet (fun _ => false), 0, 1⟩
  let A (i : ℕ) (j : J i) (μ : ProbabilityMeasure W) :=
    receive (K i) (fun _ => ()) (fun _ => (M.panel.law (n i) μ).bind j.1.kernel)
  let D (i : ℕ) (j : J i) := recover (K i) j.2.1 j.2.2
  suffices ∃ j : ∀ i, J i,
      Experiments.Uniform (fun i => A i (j i)) (populationMean g) (fun i => D i (j i)) by
    obtain ⟨j, hj⟩ := this
    exact ⟨fun i => (j i).1, fun i => (j i).2.1, fun i => (j i).2.2, hj⟩
  apply Experiments.uniform_select_law A D
  intro ε hε
  obtain ⟨k, u, a, ha, t, ht⟩ := score_robust hc hg h (half_pos hε)
  obtain ⟨l, R, hR, b⟩ := BinaryLink.bounded t
  let r := min (ε / 2 / R) 1
  have hr : r ∈ Ioc (0 : ℝ) 1 := ⟨lt_min (by positivity) one_pos, min_le_right _ _⟩
  have small : R * r ≤ ε / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hR).mp (min_le_left _ _)
  have tb : Tendsto (fun i => 2 * Real.exp (-r ^ 2 * total (K i) / 2)) atTop (𝓝 0) := by
    have z : Tendsto (fun i => -r ^ 2 * total (K i) / 2) atTop atBot := by
      simp_rw [neg_mul]
      exact (tendsto_neg_atTop_atBot.comp (hs.const_mul_atTop
        (sq_pos_of_pos hr.1))).atBot_div_const (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp z).const_mul 2
  filter_upwards [u, hs.eventually (eventually_gt_atTop 0), tb.eventually_lt_const hε]
    with i hi hs' hb
  let v := t ∘ M.panel.take hi
  have bv (w : Row (n i)) : v w ∈ Icc l (l + R) := b _
  refine ⟨⟨ask hR bv, l, R⟩, fun μ => ?_⟩
  have bias : |(M.panel.law (n i) μ).expect v - populationMean g μ| < ε / 2 := by
    have e := ht μ ((M.rows k).population μ) (by rw [dist_self]; exact ha.1.le)
    have eq := congrArg (fun p => ProbDist.expect p t) (M.panel.truncate hi μ)
    simp only [ProbDist.expect_map] at eq
    unfold v Function.comp
    rw [eq]
    exact e
  refine le_trans (ProbDist.chance_mono _ ?_)
    ((recover_tail (K i) (M.panel.law (n i) μ) hR bv hr hs').trans hb.le)
  intro w hw
  change ε ≤ dist (recover (K i) l R w) (populationMean g μ) at hw
  rw [Real.dist_eq] at hw
  linarith only [hw, bias, small, abs_sub_le (recover (K i) l R w)
    ((M.panel.law (n i) μ).expect v) (populationMean g μ)]

/-- For nonconstant continuous means this one common question matches
central access to all records with noiseless feedback. -/
theorem common_iff (hc : M.ContinuousRows) (hg : Continuous g) {x y : W} (hne : g x ≠ g y) :
    Common M g n K ↔ IdentifiedAlong M.panel (populationMean g) n ∧
      Tendsto (fun i => total (K i)) atTop atTop := by
  let _ : Nonempty (ProbabilityMeasure W) := ⟨⟨Measure.dirac x, inferInstance⟩⟩
  refine ⟨fun h => ?_, fun ⟨h, hs⟩ => common_uniform hc hg h hs⟩
  exact (Survey.central_iff hc.regular (continuous_populationMean hg)
    (infinite_means hg hne)).mp h.sent.central

theorem common_central_iff (hc : M.ContinuousRows) (hg : Continuous g)
    {x y : W} (hne : g x ≠ g y) :
    Common M g n K ↔ Central K (M.panel.experiments n N) (populationMean g) := by
  let _ : Nonempty (ProbabilityMeasure W) := ⟨⟨Measure.dirac x, inferInstance⟩⟩
  rw [common_iff hc hg hne, Survey.central_iff hc.regular (continuous_populationMean hg)
    (infinite_means hg hne)]

end Rati.SLT.BinaryEvidence.HistoryModel
