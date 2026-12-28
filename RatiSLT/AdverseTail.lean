/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdverseOdds
import RatiSLT.ThresholdForce

/-! # Retaining too much under the adverse prior

Once a rule keeps the whole central region, its gain is at most
the share of the reward report in the remaining tail. The adverse
prior makes this negligible above the critical exponent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {b k : ℝ} {U : ℕ → Ω → ℝ}
variable {n : ℕ}
variable {K : ℝ} {A : ℕ → ℝ}

theorem gap_tail (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hn : 1 < atomSize D R n)
    (hp : 0 < p) (hu : Retention (U n))
    (hc : ∀ ω, scorePosition D Y (atomSize D R) n ω ≤ c ^ 2 → U n ω = 1) :
    decisionGap P D Y R S p n (U n) ≤
      P.real {ω | c ^ 2 < scorePosition D Y (atomSize D R) n ω} /
        (∫ ω, fullReport D Y R S p n ω ∂P) := by
  have ho := reward_order hx hr hs hn hp
  have he := ho.second.mono (Retention.below ho.measurable (c ^ 2)) hu (by
    intro ω
    by_cases he : scorePosition D Y (atomSize D R) n ω ≤ c ^ 2
    · simp [belowScore, he, hc ω he]
    simpa [belowScore, he] using (hu.unit ω).1)
  exact (sub_le_sub (ho.first.mem hu).2 he).trans (ho.second.tail_le ho.measurable
    (fun _ => (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _) hs hp hr).2) _)

theorem critical_tail (hx : IsProbeSample P (D n) 0 (Y n))
    (hn : 1 < atomSize D R n)
    (hc : (p / 4 + q) * Real.log (time (D n)) ≤ c ^ 2 * Real.log (atomSize D R n)) :
    P.real {ω | c ^ 2 < scorePosition D Y (atomSize D R) n ω} ≤
      2 / time (D n) ^ (p / 4 + q) := by
  refine (measureReal_mono ?_).trans (log_tail_upper hx _)
  intro ω hω
  have he := (lt_div_iff₀ (mul_pos zero_lt_two (Real.log_pos hn))).mp
    (show c ^ 2 < statistic D Y n ω ^ 2 / (2 * Real.log (atomSize D R n)) from hω)
  change 2 * Real.log (time (D n)) * (p / 4 + q) < statistic D Y n ω ^ 2
  linarith only [he, hc]

theorem price_floor (hv : 1 < atomSize D R n)
    (hn : 1 ≤ Real.log (atomSize D R n)) (hp : 0 < p) :
    Real.sqrt (p / (p + 1)) / time (D n) ^ (p / 4) ≤ priceUnit D R p n := by
  have h₁ := zero_lt_one.trans_le hn
  rw [priceUnit_eq hv hp, Real.div_rpow (by positivity) (time_pos _).le, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (time_pos _).le _)
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (Real.one_le_rpow (by linarith only [hn]) (by positivity))

private theorem tail_price {g m u d t L : ℝ} (hp : 0 < p)
    (hd : 0 < d) (ht : 0 < t) (hl : 0 < L)
    (he : 1 / (2 * p) ≤ m * L ^ 2) (hv : d / t ^ (p / 4) ≤ u)
    (hg : g ≤ 2 / t ^ (p / 4 + q) / m) :
    g / u ≤ (4 * p / d) * (L ^ 2 / t ^ q) := by
  rw [Real.rpow_add ht] at hg
  have hf : 1 / (2 * p) / L ^ 2 ≤ m := (div_le_iff₀ (by positivity)).mpr he
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hf
  refine (div_le_div₀ (by positivity) hg (by positivity) hv).trans ?_
  refine (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hf) (by positivity)).trans_eq ?_
  field_simp
  norm_num

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hp : 0 < p)
include hx hd ht hv hp

theorem adverse_tail (hu : ∀ᶠ n in atTop, Retention (U n))
    (hc : ∀ᶠ n in atTop, ∀ ω, scorePosition D Y (atomSize D R) n ω ≤ c ^ 2 → U n ω = 1)
    (q : ℝ) :
    ∀ᶠ n in atTop, (p / 4 + q) * Real.log (time (D n)) ≤ c ^ 2 * Real.log (atomSize D R n) →
      decisionGap P D Y R (adverseOdds D R) p n (U n) / priceUnit D R p n ≤
        (4 * p / Real.sqrt (p / (p + 1))) * (Real.log (time (D n)) ^ 2 / time (D n) ^ q) := by
  have hs := adverse_nonneg hv.grows
  have h := adverse_valid ht hv
  filter_upwards [hu, hc, hs, hv.positive, hv.grows.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp hv.grows).eventually (eventually_ge_atTop 1),
    adverse_risk hx hd ht hv hp, (reward_tradeoff hx hd ht h hs hp).second,
    (time_top (n := id) ht).eventually (eventually_gt_atTop 1)]
    with n hi he hs' hr hn hl hm hw ht' hb
  exact tail_price hp (by positivity) (time_pos _) (Real.log_pos ht') hm (price_floor hn hl hp)
    ((gap_tail (hx n) hr.le hs' hn hp hi he).trans (div_le_div_of_nonneg_right
      (critical_tail (hx n) hn hb) hw.pos.le))

theorem adverse_constraint (hu : ∀ᶠ n in atTop, Retention (U n))
    (hf : SaddleFloor P D Y R (adverseOdds D R) p U)
    (hc : ∀ᶠ n in atTop, ∀ ω, scorePosition D Y (atomSize D R) n ω ≤ c ^ 2 → U n ω = 1)
    (hq : 0 < q) :
    ∀ᶠ n in atTop, c ^ 2 * Real.log (atomSize D R n) <
      (p / 4 + q) * Real.log (time (D n)) := by
  have hh := ((isLittleO_log_rpow_rpow_atTop 2 hq).tendsto_div_nhds_zero.comp
    (time_top (n := id) ht)).const_mul (4 * p / Real.sqrt (p / (p + 1)))
  simp only [mul_zero, Real.rpow_ofNat, Function.comp_apply, id_eq] at hh
  have hg := leastGap_pos hp
  filter_upwards [adverse_tail hx hd ht hv hp hu hc q, hf _ (half_lt_self hg),
    hh.eventually (gt_mem_nhds (half_pos hg))] with n hn hi hl
  exact lt_of_not_ge fun he => hi.not_ge ((hn he).trans hl.le)

end Rati.SLT.DiscountProbe.Local
