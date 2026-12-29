/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeIntervals
import RatiSLT.SignalRanks
import Rati.Learning.RankTracking

/-! # Posterior ranks move slowly in predictable information

The signal can be nonzero and every probe can depend on the past.
On each bounded interval of accumulated squared mismatch the change
in Fisher information is bounded too. Centering the score under
the true law gives a common estimate for all sufficiently late
intervals of this length.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open Fisher
variable {f : ℝ → ℝ}
open Tube

theorem information_step (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    information (H.designs X ω (i + 1)) u = information (H.designs X ω i) u +
      H.pick i (history X i ω) ^ 2 * (1 - tanh (H.pick i (history X i ω) * u) ^ 2) := by
  have he := SelfNormalized.clock_succ (H.fisherRoot u X ω) i
  rw [← fisherTime_eq, fisherTime, fisherTime, fisherRoot_sq] at he
  linarith only [he]

theorem information_gain (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (hi : i ≤ n) :
    information (H.designs X ω n) u - information (H.designs X ω i) u ∈
      Icc 0 (H.timePath X n ω - H.timePath X i ω) := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [information_step, time_succ]
    have ht := (sq_le_one_iff_abs_le_one _).mpr
      (tanh_abs_le_one (H.pick n (history X n ω) * u))
    have hm := sq_nonneg (H.pick n (history X n ω))
    exact ⟨by linarith only [ih.1, mul_nonneg hm (sub_nonneg.mpr ht)],
      by linarith only [ih.2, mul_nonneg hm (sq_nonneg (tanh (H.pick n (history X n ω) * u)))]⟩

private theorem move_bound {t b c C : ℝ} (ht : 1 < t) (hb : 1 ≤ b)
    (hc : b ≤ c) (hu : c ≤ b + C) (hs : |v - s| ≤ log t) :
    dist (v / √c) (s / √b) ≤ log t / √b + C * (|s| / b) := by
  have hp := zero_lt_one.trans_le hb
  have hp' := hp.trans_le hc
  have hr := sqrt_le_sqrt hc
  have hC : 0 ≤ C := by linarith only [hc, hu]
  have hl := log_pos ht
  rw [Real.dist_eq, ← mul_le_mul_iff_left₀ (sqrt_pos.mpr hp')]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (by positivity))
  have he : |(√c - √b) * (s / √b)| ≤ C * (|s| / √b) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hr), abs_div, abs_of_pos (sqrt_pos.mpr hp)]
    exact mul_le_mul_of_nonneg_right (short_root hb hc hu) (by positivity)
  rw [show |v / √c - s / √b| * √c = |(v / √c - s / √b) * √c| by
      rw [abs_mul, abs_of_pos (sqrt_pos.mpr hp')],
    show (v / √c - s / √b) * √c = v - s - (√c - √b) * (s / √b) by field_simp; ring,
    add_mul, div_mul_cancel₀ _ (sqrt_pos.mpr hp).ne', mul_assoc,
    show |s| / b * √b = |s| / √b by
      rw [div_mul_eq_mul_div, div_eq_div_iff hp.ne' (sqrt_pos.mpr hp).ne', mul_assoc,
        mul_self_sqrt hp.le]]
  exact (abs_sub _ _).trans (add_le_add hs he)

theorem SignalPath.clock (h : H.SignalPath u X ω) : Clock (fun n => H.timePath X n ω) := by
  refine ⟨fun n => zero_lt_two.trans_le (H.time_ge X n ω), H.time_mono X ω,
    fun n => ?_, h.grow⟩
  rw [time_succ]
  exact add_le_add le_rfl (h.bounded.step _)

theorem SignalPath.stable (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
    (hs : ∀ C : ℕ, ∀ᶠ i in atTop, ∀ n ≥ i, H.timePath X n ω ≤ H.timePath X i ω + C →
      |H.scorePath u X n ω - H.scorePath u X i ω| ≤ log (H.timePath X i ω)) :
    Stable (fun i => H.timePath X i ω) (H.fisherScore u X ω) := by
  intro C ε hε
  have he := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num :
    (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp h.grow
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow, Function.comp_def] at he
  have hh := (he.div_const √curvature).add
    (((h.upper.sublinear h.grow).abs.div_const curvature).const_mul (C : ℝ))
  simp only [abs_zero, zero_div, mul_zero, add_zero] at hh
  filter_upwards [h.information_ge hu, (h.information_top hu).eventually
    (eventually_ge_atTop 1), hs C, hh.eventually (gt_mem_nhds hε)] with i hi hip hd hl n hn he'
  have hp := one_lt_two.trans_le (H.time_ge X i ω)
  have ht := zero_lt_one.trans hp
  have hk := curvature_pos
  have hv := H.information_gain u X ω hn
  apply lt_of_le_of_lt _ hl
  refine (move_bound (C := C) hp hip (sub_nonneg.mp hv.1)
    (by linarith only [hv.2, he']) (hd n hn he')).trans ?_
  rw [div_div, mul_comm (√_), ← sqrt_mul hk.le, abs_div, abs_of_pos ht, div_div,
    mul_comm (H.timePath X i ω) curvature]
  exact add_le_add (div_le_div_of_nonneg_left (log_pos hp).le
    (by positivity) (sqrt_le_sqrt hi)) (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hi) (Nat.cast_nonneg _))

structure StableSignal (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.NormalSignal u X ω where
  slow : Stable (fun i => H.timePath X i ω) (H.fisherScore u X ω)

theorem Follows.ae_stable_signal [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.StableSignal u X ω := by
  filter_upwards [hx.ae_normal_signal hb hu, hx.ae_short hb] with ω hh hs ht
  exact ⟨hh ht, (hh ht).stable hu (hs ht)⟩

namespace StableSignal
variable (h : H.StableSignal u X ω) (hu : |u| < 1)
include h hu

theorem truth_stable (hf : LocalPrior f u) :
    Stable (fun i => H.timePath X i ω) (H.credibility X ω f (Iic u)) :=
  NormalRank.reverse_stable h.slow ((h.regular hu).truth hf)

theorem magnitude_stable (hn : u ≠ 0) (hf : LocalPrior f u) :
    Stable (fun i => H.timePath X i ω) (H.credibility X ω f (Icc (-|u|) |u|)) := by
  rcases hn.lt_or_gt with hs | hs
  · rw [abs_of_neg hs, neg_neg]
    exact NormalRank.stable h.slow ((h.regular hu).left_edge hf hs)
  rw [abs_of_pos hs]
  exact NormalRank.reverse_stable h.slow ((h.regular hu).right_edge hf hs)

theorem radial_stable (hn : u ≠ 0) :
    Stable (fun i => H.timePath X i ω) (H.radialMass u X ω) :=
  h.magnitude_stable hu hn (LocalPrior.flat _)

end StableSignal

end Rati.SLT.DiscountProbe.ProbePlan
