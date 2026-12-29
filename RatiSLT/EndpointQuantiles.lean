/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointScale
import Rati.Learning.QuantileScale
import Rati.Learning.TiltedChance

/-! # Posterior quantiles from weighted volume at an atom

The lower quantile uses only local indistinguishability.
A fixed tilt suffices for the upper quantile. Stronger
tilts certify that every positive multiple of the scale
is reached from below with chance bounded away from zero.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {Y : ℕ → Type*} [∀ n, Fintype (Y n)]
    {P : ∀ n, LawFamily W (Y n)} {x : W} {K g : W → ℝ} {T : ℕ → ℝ}
    {π : Measure W} [IsProbabilityMeasure π] {l m : ℝ}

variable (he : EndpointScale P x K T)
    (hg : BoundedReport g) (hn : ∀ w, 0 ≤ g w)
    (hv : HasLLCExponentsOn (weightedPrior π g) univ K l m)
include he hg hn hv

theorem EndpointScale.posterior_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop, ((P n).law x).chance
      (fun y => (P n).posterior π g y ≤ b * laplaceScale l m (T n)) ≤ ε := by
  obtain ⟨c, hc, hh⟩ := he.close _ (half_pos hε)
  obtain ⟨a, ha, hv'⟩ := rescaled_volume_lower hv hc
  let b := a * (ε / 2)
  have hb : 0 < b := mul_pos ha (half_pos hε)
  refine ⟨b, hb, ?_⟩
  filter_upwards [hh, he.grows.eventually hv', he.grows.eventually laplaceScale_eventually_pos]
    with n hd hu ht
  let r := laplaceScale l m (T n)
  have hr : 0 < r := ht
  have hh := (P n).posterior_small (π := π) hg hn
    (measurableSet_le he.measurable measurable_const) hd (mul_pos hb hr).le
  by_contra! h
  apply (not_lt_of_ge hh)
  refine (show b * r = a * r * (ε / 2) by unfold b; ring).trans_lt ?_
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hu
    ((lt_sub_iff_add_lt).mpr ((add_halves ε).trans_lt h)) (half_pos hε).le
    ((mul_pos ha hr).trans_le hu)

variable [MeasurableSingletonClass W] (hp : 0 < π.real {x}) (hl : 0 < l)
include hp hl

theorem EndpointScale.posterior_scale :
    ProbDist.QuantileScale (fun n => (P n).law x) (fun n => (P n).posterior π g)
      (fun n => laplaceScale l m (T n)) := by
  refine ⟨he.grows.eventually laplaceScale_eventually_pos,
    fun _ h => he.posterior_lower hg hn hv h, ?_⟩
  intro ε hε
  obtain ⟨B, hB, hh⟩ := he.posterior_tilts hg hn hp hv hl (b := 1) one_pos
  let a := ε / 2 / B
  let b := (a * (ε / 2))⁻¹
  have ha : 0 < a := div_pos (half_pos hε) hB
  have hb : 0 < b := inv_pos.mpr (mul_pos ha (half_pos hε))
  refine ⟨b, hb, ?_⟩
  filter_upwards [hh, he.grows.eventually (eventually_gt_atTop 1)] with n ht hu
  have hr := laplaceScale_pos (lam := l) (theta := m) hu
  obtain ⟨f, hf, _, _, hi, he⟩ := ht
  refine (((P n).law x).chance_above_tilt ((P n).posterior_nonnegative π hn)
    hf ha (mul_pos hb hr)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hi ha.le)
    (div_le_div_of_nonneg_right he (by positivity))).trans_eq ?_
  rw [show a * B = ε / 2 from div_mul_cancel₀ _ hB.ne',
    show (1 : ℝ) * laplaceScale l m (T n) / (a * (b * laplaceScale l m (T n))) = ε / 2 by
      unfold b
      field_simp, add_halves]

theorem EndpointScale.posterior_small_values :
    ProbDist.SmallValues (fun n => (P n).law x) (fun n => (P n).posterior π g)
      (fun n => laplaceScale l m (T n)) := by
  intro b hb
  obtain ⟨B, hB, hh⟩ := he.posterior_tilts hg hn hp hv hl (b := b / 4) (by positivity)
  let a := (4 * B)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a / 2, half_pos ha, ?_⟩
  filter_upwards [hh, he.grows.eventually (eventually_gt_atTop 1)] with n ht hu
  have hr := laplaceScale_pos (lam := l) (theta := m) hu
  obtain ⟨f, hf, hu, hs, _, he⟩ := ht
  have hh := ((P n).law x).chance_below_tilt ((P n).posterior_nonnegative π hn)
    (fun y => (hf y).le) ha (mul_pos hb hr)
  rw [hu] at hh
  have h := hh.trans (add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_left hs ha.le) _)
      (div_le_div_of_nonneg_right he (by positivity)))
  rw [show a * B = 1 / 4 by unfold a; field_simp,
    show b / 4 * laplaceScale l m (T n) / (b * laplaceScale l m (T n)) = 1 / 4 by
      field_simp] at h
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  field_simp at h
  linarith only [h]

end Rati.SLT.LawFamily
