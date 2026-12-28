/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeIntervals
import RatiSLT.PeakSeries
import Rati.Learning.NarrowRuns

/-! # Repeated decisions on clocks with bounded information gain -/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open Tube NormalBand
variable {J : ProbePlan} {C k m : ℕ} {T S : ℕ → ℝ}
variable {q : ℝ} {p : ℕ → Prop}

theorem Typical.score_log (h : H.Typical X ω) :
    ∀ᶠ i in atTop, |H.standardized X i ω| ≤ log (H.timePath X i ω) := by
  filter_upwards [h.normalized_upper.eventual 3 (by norm_num),
    h.approx.log_top.eventually (eventually_ge_atTop 3),
    h.lil.loglog_top.eventually (eventually_gt_atTop 0)] with i hu he hp
  change 3 ≤ log (H.timePath X i ω) at he
  have hl : 0 < log (H.timePath X i ω) := by linarith only [he]
  rw [← sq_le_sq₀ (abs_nonneg _) hl.le, sq_abs]
  nlinarith only [(div_lt_iff₀ hp).mp hu, log_le_self hl.le, he]

structure SlowPath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.SupportedPath X ω where
  slow : ∀ q ∈ Ioo (0 : ℝ) (1 / 2), Slow (fun i => H.timePath X i ω)
    (fun i => H.standardized X i ω) q

theorem Follows.ae_slow [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.SlowPath X ω := by
  filter_upwards [hx.ae_supported hb, hx.ae_short hb] with ω hh hs ht
  refine ⟨hh ht, fun q hq => ?_⟩
  have hz := (hh ht).toTypical.score_log
  simp_rw [standardized_eq] at hz ⊢
  exact slow_of_log (hh ht).clock hq hz (hs ht)

namespace SlowPath

variable (h : H.SlowPath X ω)
include h

theorem left (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (a : ℝ) :
    Dwell (fun i => H.timePath X i ω) (fun i =>
      H.timePath X i ω ^ q * (a - H.standardized X i ω) ∈ Icc (1 : ℝ) 5) :=
  (h.slow q hq).left h.toSupportedPath.clock hq.1 h.toTypical.recurrent a

theorem right (hq : q ∈ Ioo (0 : ℝ) (1 / 2)) (a : ℝ) :
    Dwell (fun i => H.timePath X i ω) (fun i =>
      H.timePath X i ω ^ q * (H.standardized X i ω - a) ∈ Icc (1 : ℝ) 5) :=
  (h.slow q hq).right h.toSupportedPath.clock hq.1 h.toTypical.recurrent a

theorem stable (hp : StableAt (fun i => H.standardized X i ω) p a) :
    Dwell (fun i => H.timePath X i ω) p := by
  obtain ⟨ε, he, hs⟩ := hp
  have ht := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    h.lil.grow).const_mul_atTop he
  apply (h.right (q := 1 / 4) (by constructor <;> norm_num) a).mono
  filter_upwards [hs, ht.eventually (eventually_gt_atTop 5)] with i hi hu hn
  apply hi
  have ht' := rpow_pos_of_pos (zero_lt_two.trans_le (H.time_ge X i ω)) (1 / 4 : ℝ)
  have hl := pos_of_mul_pos_right (zero_lt_one.trans_le hn.1) ht'.le
  rw [abs_of_pos hl, ← mul_lt_mul_iff_right₀ ht', mul_comm _ ε]
  exact hn.2.trans_lt hu

theorem counts (hg : BoundedGain (fun i => H.timePath X i ω))
    (hp : StableAt (fun i => H.standardized X i ω) p a)
    (hn : StableAt (fun i => H.standardized X i ω) (fun i => ¬p i) b) :
    AllFrequencies Occupation.count p :=
  (h.stable hp).all (h.stable hn) h.toSupportedPath.clock hg

end SlowPath
end Rati.SLT.DiscountProbe.ProbePlan
