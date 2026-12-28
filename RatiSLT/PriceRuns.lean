/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NarrowPrices
import RatiSLT.ProbeDwell

/-! # One-sided disagreement for nearly matched prices

A gap in inverse prices larger than t^(-q) for some q below one
half gives arbitrarily long strict reversals in one direction.
If multiplying the number of actions changes information by a
bounded amount, the fraction of such decisions has every possible
subsequential limit. The opposite reversal eventually disappears.
-/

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
variable {y : ℕ → ℝ}

/-- Positive prices with an inverse level sufficiently far below the cutoff. -/
def BelowPrice (T : ℕ → ℝ) (q b : ℝ) (y : ℕ → ℝ) :=
  (∀ᶠ i in atTop, 0 < y i) ∧
  Tendsto (fun i => T i ^ q * (b - inverseLevel (T i) (y i))) atTop atTop

/-- Positive prices with an inverse level sufficiently far above the cutoff. -/
def AbovePrice (T : ℕ → ℝ) (q b : ℝ) (y : ℕ → ℝ) :=
  (∀ᶠ i in atTop, 0 < y i) ∧
  Tendsto (fun i => T i ^ q * (inverseLevel (T i) (y i) - b)) atTop atTop

namespace Typical
variable (h : H.Typical X ω)
include h

theorem ordered_below (hq : q < 1)
    (hy : BelowPrice (fun i => H.timePath X i ω) q (logShift a) y) :
    ∀ᶠ i in atTop, 1 + a ^ 2 ≤ H.directLevel X ω i → y i < H.latentPath X i ω := by
  filter_upwards [h.price_accuracy hq zero_lt_one, hy.1,
    hy.2.eventually (eventually_ge_atTop 2)] with i he hp hb hd
  rw [inverse_lt_latent H X ω i hp]
  exact inverse_high (rpow_pos_of_pos (zero_lt_two.trans_le (H.time_ge X i ω)) q)
    he.1 he.2 hb hd

theorem ordered_above (hq : q < 1)
    (hy : AbovePrice (fun i => H.timePath X i ω) q (logShift a) y) :
    ∀ᶠ i in atTop, H.directLevel X ω i ≤ 1 + a ^ 2 → H.latentPath X i ω < y i := by
  filter_upwards [h.price_accuracy hq zero_lt_one, hy.1,
    hy.2.eventually (eventually_ge_atTop 2)] with i he hp hb hd
  rw [latent_lt_inverse H X ω i hp]
  exact inverse_low (rpow_pos_of_pos (zero_lt_two.trans_le (H.time_ge X i ω)) q)
    he.1 he.2 hb hd

end Typical

namespace SlowPath
variable (h : H.SlowPath X ω)
include h

theorem dwell_below (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hy : BelowPrice (fun i => H.timePath X i ω) q (logShift a) y) :
    Dwell (fun i => H.timePath X i ω) (fun i =>
      H.directLevel X ω i < 1 + a ^ 2 ∧ y i < H.latentPath X i ω) := by
  have ht := ((tendsto_rpow_atTop hq.1).comp h.lil.grow).atTop_mul_const ha
  have hq' : q < 1 := by linarith only [hq.2]
  refine (h.left hq a).mono ?_
  filter_upwards [h.toTypical.price_accuracy hq' ha, h.toTypical.price_accuracy hq' zero_lt_one,
    ht.eventually (eventually_ge_atTop 5), hy.1,
    hy.2.eventually (eventually_ge_atTop (10 * a + 6))] with i he hr ht' hp hb hz
  rw [inverse_lt_latent H X ω i hp]
  exact split_left ha (rpow_pos_of_pos (zero_lt_two.trans_le (H.time_ge X i ω)) q)
    ht' he.1 hr.2 hb hz

theorem dwell_above (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hy : AbovePrice (fun i => H.timePath X i ω) q (logShift a) y) :
    Dwell (fun i => H.timePath X i ω) (fun i =>
      1 + a ^ 2 < H.directLevel X ω i ∧ H.latentPath X i ω < y i) := by
  have ht := (tendsto_rpow_atTop hq.1).comp h.lil.grow
  have hq' : q < 1 := by linarith only [hq.2]
  refine (h.right hq a).mono ?_
  filter_upwards [h.toTypical.price_accuracy hq' ha, h.toTypical.price_accuracy hq' zero_lt_one,
    ht.eventually (eventually_ge_atTop 5), hy.1,
    hy.2.eventually (eventually_ge_atTop (10 * a + 6))] with i he hr ht' hp hb hz
  rw [latent_lt_inverse H X ω i hp]
  exact split_right ha (rpow_pos_of_pos (zero_lt_two.trans_le (H.time_ge X i ω)) q)
    ht' he.1 hr.2 hb hz

theorem counts_below (hg : BoundedGain (fun i => H.timePath X i ω))
    (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hy : BelowPrice (fun i => H.timePath X i ω) q (logShift a) y) :
    AllFrequencies Occupation.count (fun i =>
      H.directLevel X ω i < 1 + a ^ 2 ∧ y i < H.latentPath X i ω) := by
  obtain ⟨z, hz⟩ := (direct_report.top.eventually (eventually_gt_atTop (1 + a ^ 2))).exists
  exact (h.dwell_below ha hq hy).all
    (h.stable ((StableAt.gt direct_report.continuous h.toTypical.direct_approx hz).mono
      fun _ hi hh => hi.not_gt hh.1)) h.toSupportedPath.clock hg

theorem counts_above (hg : BoundedGain (fun i => H.timePath X i ω))
    (ha : 0 < a) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (hy : AbovePrice (fun i => H.timePath X i ω) q (logShift a) y) :
    AllFrequencies Occupation.count (fun i =>
      1 + a ^ 2 < H.directLevel X ω i ∧ H.latentPath X i ω < y i) := by
  have hz : 1 + (0 : ℝ) ^ 2 < 1 + a ^ 2 := by nlinarith only [sq_pos_of_pos ha]
  exact (h.dwell_above ha hq hy).all
    (h.stable ((StableAt.lt direct_report.continuous h.toTypical.direct_approx hz).mono
      fun _ hi hh => hi.not_gt hh.1)) h.toSupportedPath.clock hg

end SlowPath
end Rati.SLT.DiscountProbe.ProbePlan
