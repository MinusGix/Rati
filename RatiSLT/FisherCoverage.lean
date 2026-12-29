/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherPosterior
import Rati.Learning.RankFrequencies

/-! # One-sided and interval posterior probabilities

The approximation is simultaneous over the endpoints. A cutoff
strictly away from the true signal becomes deterministic. At
the truth the approximation retains the random score.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Fisher
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w x y z r b c : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool} {n : ℕ}
  {g f : ℝ → ℝ}
open ProbabilityTheory
open Rati.Learning.NormalRank

def probability (d : ι → ℝ) (a : ι → Bool) (f : ℝ → ℝ) (S : Set ℝ) :=
  posteriorMean volume ProductModel.unitInterval (S.indicator 1)
    (fun x => f x * likelihood d a x)

theorem point_le (hi : 0 < information d u) :
    point d a u z ≤ x ↔ z ≤ readout d a u x := by
  rw [point, readout, ← le_sub_iff_add_le', div_le_iff₀' (sqrt_pos.mpr hi)]

theorem le_point (hi : 0 < information d u) :
    x ≤ point d a u z ↔ readout d a u x ≤ z := by
  rw [point, readout, ← sub_le_iff_le_add', le_div_iff₀' (sqrt_pos.mpr hi)]

theorem readout_mono (d : ι → ℝ) (a : ι → Bool) (u : ℝ) : Monotone (readout d a u) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (sub_le_sub_right h _) (sqrt_nonneg _)

theorem rank_interval (h : x ≤ y) :
    (gaussianReal 0 1).real (Icc x y) = rank y - rank x := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [rank, rank, ← measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic, Iic_sdiff_Iic]
  exact measureReal_congr Ioc_ae_eq_Icc.symm

namespace Regular
variable (h : Regular D A u)
include h

theorem events (hf : LocalPrior f u) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ S, MeasurableSet S →
      |probability (D n) (A n) f S - (gaussianReal 0 1).real
        (point (D n) (A n) u ⁻¹' S)| < ε := by
  intro ε hε
  filter_upwards [h.original_scale hf ε hε] with n hn S hs
  have hc : Continuous (point (D n) (A n) u) := by unfold point; fun_prop
  have he := hn (S.indicator 1) (measurable_const.indicator hs) (fun z => by
    by_cases hz : z ∈ S <;> simp [hz])
  have hh : (fun z => S.indicator (1 : ℝ → ℝ) (point (D n) (A n) u z)) =
      (point (D n) (A n) u ⁻¹' S).indicator 1 := by
    ext z
    by_cases hz : point (D n) (A n) u z ∈ S <;> simp [hz]
  rw [hh, integral_indicator_one (hs.preimage hc.measurable)] at he
  exact he

theorem cdf (hf : LocalPrior f u) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x,
      |probability (D n) (A n) f (Iic x) - rank (readout (D n) (A n) u x)| < ε := by
  intro ε hε
  filter_upwards [h.events hf ε hε, h.positive] with n he hn x
  have hh := he (Iic x) measurableSet_Iic
  rw [show point (D n) (A n) u ⁻¹' Iic x = Iic (readout (D n) (A n) u x) by
    ext; simp [point_le hn]] at hh
  exact hh

theorem intervals (hf : LocalPrior f u) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ x y, x ≤ y →
      |probability (D n) (A n) f (Icc x y) -
        (rank (readout (D n) (A n) u y) - rank (readout (D n) (A n) u x))| < ε := by
  intro ε hε
  filter_upwards [h.events hf ε hε, h.positive] with n he hn x y hxy
  have hh := he (Icc x y) measurableSet_Icc
  rw [show point (D n) (A n) u ⁻¹' Icc x y =
      Icc (readout (D n) (A n) u x) (readout (D n) (A n) u y) by
    ext; simp [point_le hn, le_point hn], rank_interval (readout_mono _ _ _ hxy)] at hh
  exact hh

theorem truth (hf : LocalPrior f u) :
    Tendsto (fun n => probability (D n) (A n) f (Iic u) -
      rank (-(score (D n) u (A n) / √(information (D n) u)))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.cdf hf ε hε, h.positive] with n he hn
  rw [Real.dist_eq, sub_zero, ← readout_true hn]
  exact he _

theorem above (hx : u < x) :
    Tendsto (fun n => rank (readout (D n) (A n) u x)) atTop (𝓝 1) :=
  top.comp (h.root_top.atTop_mul_pos (sub_pos.mpr hx) (h.center_limit.const_sub _))

theorem below (hx : x < u) :
    Tendsto (fun n => rank (readout (D n) (A n) u x)) atTop (𝓝 0) := by
  have hh := top.comp (h.root_top.atTop_mul_pos (sub_pos.mpr hx) (h.center_limit.sub_const _))
  have ht := hh.const_sub 1
  rw [sub_self] at ht
  refine ht.congr fun n => ?_
  rw [Function.comp_apply, ← neg]
  simp only [readout, ← mul_neg, neg_sub]

theorem window (hf : LocalPrior f u) (hxy : x ≤ y) :
    Tendsto (fun n => probability (D n) (A n) f (Icc x y) -
      (rank (readout (D n) (A n) u y) - rank (readout (D n) (A n) u x))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.intervals hf ε hε] with n hn
  rw [Real.dist_eq, sub_zero]
  exact hn x y hxy

theorem inner (hf : LocalPrior f u) (hr : 0 ≤ r) (hx : r < |u|) :
    Tendsto (fun n => probability (D n) (A n) f (Icc (-r) r)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => rank (readout (D n) (A n) u r) -
      rank (readout (D n) (A n) u (-r))) atTop (𝓝 0) := by
    rcases lt_abs.mp hx with hu | hu
    · simpa only [sub_zero] using
        (h.below hu).sub (h.below ((neg_le_self hr).trans_lt hu))
    have he : u < -r := by linarith only [hu]
    simpa only [sub_self] using (h.above (he.trans_le (neg_le_self hr))).sub (h.above he)
  simpa only [add_zero, sub_add_cancel] using (h.window hf (neg_le_self hr)).add hh

theorem outer (hf : LocalPrior f u) (hx : |u| < r) :
    Tendsto (fun n => probability (D n) (A n) f (Icc (-r) r)) atTop (𝓝 1) := by
  have hh := (h.above (abs_lt.mp hx).2).sub (h.below (abs_lt.mp hx).1)
  simpa only [sub_zero, zero_add, sub_add_cancel] using
    (h.window hf (neg_le_self ((abs_nonneg _).trans hx.le))).add hh

theorem right_edge (hf : LocalPrior f u) (hu : 0 < u) :
    Tendsto (fun n => probability (D n) (A n) f (Icc (-u) u) -
      rank (-(score (D n) u (A n) / √(information (D n) u)))) atTop (𝓝 0) := by
  have he := (h.window hf (neg_le_self hu.le)).sub (h.below (neg_lt_self hu))
  rw [sub_self] at he
  refine he.congr' ?_
  filter_upwards [h.positive] with n hn
  rw [readout_true hn]
  ring

theorem left_edge (hf : LocalPrior f u) (hu : u < 0) :
    Tendsto (fun n => probability (D n) (A n) f (Icc u (-u)) -
      rank (score (D n) u (A n) / √(information (D n) u))) atTop (𝓝 0) := by
  have hl : u < -u := by linarith only [hu]
  have he := (h.window hf hl.le).add ((h.above hl).sub_const 1)
  rw [sub_self, add_zero] at he
  refine he.congr' ?_
  filter_upwards [h.positive] with n hn
  rw [readout_true hn, Rati.Learning.NormalRank.neg]
  ring

end Regular

end Rati.SLT.DiscountProbe.Fisher
