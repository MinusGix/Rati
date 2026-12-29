/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveContrast
import RatiSLT.ProbeHuber
import RatiSLT.RadialSelection

/-! # A changing true signal under predictable probes

The observer still fits a single signal. Both the probe and the
demonstrator's signal can depend on observations so far. Convergence
in mean absolute deviation weighted by squared probes suffices.
The signal can be arbitrary at times with zero probe.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Occupation MeasureTheory Set Filter BinaryEvidence
open ProductModel ScaleIdentity
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H V : ProbePlan} {ω : Ω} {n : ℕ}
  {μ : Measure ℝ} {u v r p : ℝ} {g : ℝ → ℝ}

/-- The actual half log odds use the predictable value given by V. -/
def varying (H V : ProbePlan) : ProbePlan where
  pick i a := H.pick i a * V.pick i a

def Approaches (H V : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (u : ℝ) :=
  Tendsto (mean (H.infoStep X ω) (fun i => |V.pick i (history X i ω) - u|)) atTop (𝓝 0)

theorem Growing.weights (ht : H.Growing X ω) : Weights (H.infoStep X ω) := by
  refine ⟨fun i => sq_nonneg _, ?_⟩
  simp only [funext (info_mass H X ω), sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ ht

theorem Growing.approaches (ht : H.Growing X ω)
    (hv : Tendsto (fun i => V.pick i (history X i ω)) atTop (𝓝 u)) :
    H.Approaches V X ω u :=
  ht.weights.mean_zero ((tendsto_zero_iff_abs_tendsto_zero _).mp
    (by simpa only [sub_self] using hv.sub_const u))

theorem score_contrast (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.scorePath u X n ω = H.contrastPath u H X n ω := rfl

theorem variation_bound (H V : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    |H.scorePath u X n ω - (H.varying V).contrastPath 1 H X n ω| ≤
      ∑ i ∈ Finset.range n, H.infoStep X ω i * |V.pick i (history X i ω) - u| := by
  rw [score_contrast, contrast_eq, contrast_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let d := H.pick i (history X i ω)
  let v := V.pick i (history X i ω)
  change |d * (sign (X i ω) - Real.tanh (d * u)) -
    d * (sign (X i ω) - Real.tanh (d * v * 1))| ≤ d ^ 2 * |v - u|
  rw [mul_one, ← mul_sub, sub_sub_sub_cancel_left, abs_mul]
  refine (mul_le_mul_of_nonneg_left (tanh_lipschitz _ _) (abs_nonneg d)).trans_eq ?_
  rw [← mul_sub, abs_mul, ← mul_assoc, ← sq, sq_abs]

theorem Approaches.score (hv : H.Approaches V X ω u) (ht : H.Growing X ω)
    (hc : LILUpper (fun n => (H.varying V).contrastPath 1 H X n ω)
      (fun n => H.timePath X n ω)) :
    Tendsto (fun n => H.scorePath u X n ω / strength (H.designs X ω n)) atTop (𝓝 0) := by
  let D := fun n => (H.varying V).contrastPath 1 H X n ω
  have he : Tendsto (fun n => (H.scorePath u X n ω - D n) / mass (H.infoStep X ω) n)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hv
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (mass_nonneg ht.weights.nonneg _)]
    exact div_le_div_of_nonneg_right (variation_bound _ _ _ _ _ _) (mass_nonneg ht.weights.nonneg _)
  have hh := he.add (hc.sublinear_shift ht 2)
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  change (_ - D n) / _ + D n / _ = _
  rw [info_mass, ← add_div, sub_add_cancel, timePath, clock, add_sub_cancel_left]
  rfl

/-- The deterministic conditions shared by stationary and drifting signals. -/
structure ConsistentScore (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) : Prop where
  bounded : H.Bounded
  grow : H.Growing X ω
  score_strength :
    Tendsto (fun n => H.scorePath u X n ω / strength (H.designs X ω n)) atTop (𝓝 0)

theorem SignalPath.consistent (h : H.SignalPath u X ω) : H.ConsistentScore u X ω :=
  ⟨h.bounded, h.grow, h.score_strength⟩

theorem ConsistentScore.strength_top (h : H.ConsistentScore u X ω) :
    Tendsto (fun n => strength (H.designs X ω n)) atTop atTop := by
  rw [designs_eq, cumulative_diverges_iff]
  exact (H.growing_iff X ω).mp h.grow

theorem ConsistentScore.radial (h : H.ConsistentScore u X ω) (hu : |u| ≤ 1) :
    RadialSelection (fun n => H.signalLikelihood X n ω) |u| :=
  radial_selection (D := H.designs X ω) (A := records X ω)
    (fun _ => h.bounded.probes_le _) hu h.strength_top h.score_strength

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- One full measure event handles every possible limiting signal,
including one determined by the path. -/
theorem Follows.ae_moving_score (hx : Follows P (H.varying V) 1 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ u : ℝ, H.Approaches V X ω u → H.ConsistentScore u X ω := by
  filter_upwards [(hx.contrast_bound H).ae_lil_upper (H.time_ge X)] with ω hh ht u hv
  exact ⟨hb, ht, hv.score ht (hh ht)⟩

theorem Follows.ae_moving_radial (hx : Follows P (H.varying V) 1 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ u : ℝ, |u| ≤ 1 → H.Approaches V X ω u →
      RadialSelection (fun n => H.signalLikelihood X n ω) |u| := by
  filter_upwards [hx.ae_moving_score hb] with ω hh ht u hu hv using (hh ht u hv).radial hu

end Rati.SLT.DiscountProbe.ProbePlan
