/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeMixture
import Rati.Learning.LogEpoch

/-! # The summable direction of the score crossing test

One mixture covers an entire epoch and all observation counts.
This part holds for any true signal. The two-sided version can
be used even if the plan has no bound on the size of a step.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}
open LogEpoch
variable {d x : ℝ} {Z : ℕ → ℝ}

private theorem upper_window (j : ℕ) (ht : t ∈ Ico (start j) (start (j + 1)))
    (hz : 1 ≤ z) (hz' : z ≤ LogEpoch.width j) :
    Real.exp (-11 * LogEpoch.width j) * Real.sqrt t ≤ z ∧
      z + 1 ≤ Real.exp (-4 * LogEpoch.width j) * Real.sqrt t := by
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2.le)
      (Real.exp_pos _).le) (le_trans ?_ hz)
    rw [start_succ, ← Real.exp_half, ← Real.exp_add, Real.exp_le_one_iff]
    linarith only [width_pos j]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1)
    (Real.exp_pos _).le)
  rw [start, ← Real.exp_half, ← Real.exp_add]
  exact le_trans (by linarith only [hz']) (Real.add_one_le_exp _)

private theorem upper_fee (hd : 0 < d) (hz : 1 ≤ z) :
    1 / (Real.exp (z ^ 2 / 2 - 1 / 2) / ((z + 1) * (7 * d))) ≤
      14 * Real.exp (1 / 2) * rate d z := by
  rw [one_div, inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_sub, Real.exp_sub, rate,
    Real.exp_neg]
  have he := mul_le_mul_of_nonneg_right (show z + 1 ≤ 2 * z by linarith only [hz])
    (show 0 ≤ d * Real.exp (1 / 2) * (Real.exp (z ^ 2 / 2))⁻¹ by positivity)
  rw [div_eq_mul_inv]
  linarith only [he]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Finite-sample control in either direction on a log-clock epoch. -/
theorem Follows.epoch_bound (hx : Follows P H s X) (hc : c ^ 2 = 1)
    (hz : 1 ≤ z) (hz' : z ≤ LogEpoch.width j) :
    P.real {ω | ∃ n, H.timePath X n ω ∈ Ico (start j) (start (j + 1)) ∧
      z * Real.sqrt (H.timePath X n ω) ≤ c * H.scorePath s X n ω} ≤
      14 * Real.exp (1 / 2) * rate (LogEpoch.width j) z := by
  let l := Real.exp (-11 * LogEpoch.width j)
  let r := Real.exp (-4 * LogEpoch.width j)
  have hd := width_pos j
  have hl : 0 < l := Real.exp_pos _
  have hr : l < r := Real.exp_lt_exp.mpr (by linarith only [hd])
  have he : Real.log r - Real.log l = 7 * LogEpoch.width j := by
    unfold r l
    rw [Real.log_exp, Real.log_exp]
    ring
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((hx.window_bound c hl hr (by have := zero_lt_one.trans_le hz; positivity)).trans
      (upper_fee hd hz))
  rintro ω ⟨n, ht, hs⟩
  have hp := zero_lt_two.trans_le (H.time_ge X n ω)
  have hw := upper_window j ht hz hz'
  refine ⟨n, ?_⟩
  rw [← he]
  exact window_high s hc hl hr (Real.sqrt_pos.mpr hp) (zero_lt_one.trans_le hz)
    hw.1 hw.2 (Real.sq_sqrt hp.le).symm hs

theorem Follows.ae_epochs (hx : Follows P H s X) (hc : c ^ 2 = 1)
    (hz : ∀ᶠ j in atTop, 1 ≤ Z j)
    (hs : Summable fun j => rate (LogEpoch.width j) (Z j)) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, Z j ≤ LogEpoch.width j → ∀ n,
      H.timePath X n ω ∈ Ico (start j) (start (j + 1)) →
        c * H.scorePath s X n ω < Z j * Real.sqrt (H.timePath X n ω) := by
  let E := fun j => {ω | Z j ≤ LogEpoch.width j ∧
    ∃ n, H.timePath X n ω ∈ Ico (start j) (start (j + 1)) ∧
      Z j * Real.sqrt (H.timePath X n ω) ≤ c * H.scorePath s X n ω}
  have he : Summable fun j => P.real (E j) := by
    apply (hs.mul_left (14 * Real.exp (1 / 2))).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hz] with j hj
    rw [Real.norm_of_nonneg measureReal_nonneg]
    by_cases h : Z j ≤ LogEpoch.width j
    · exact le_trans (measureReal_mono (fun _ hw => hw.2) (measure_ne_top _ _))
        (hx.epoch_bound hc hj h)
    have hem : E j = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ hω => h hω.1
    rw [hem, measureReal_empty]
    exact mul_nonneg (by positivity) (rate_pos (width_pos _) (zero_lt_one.trans_le hj)).le
  have hh := ENNReal.ofReal_tsum_of_nonneg (fun j => measureReal_nonneg (μ := P) (s := E j)) he
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at hh
  have hm := ae_eventually_notMem (μ := P) (s := E) (by rw [← hh]; exact ENNReal.ofReal_ne_top)
  filter_upwards [hm] with ω hω
  filter_upwards [hω] with j hj hz' n hn
  exact lt_of_not_ge fun h => hj ⟨hz', n, hn, h⟩

private theorem large_score_impossible (hd : 120 < d) (ht : 0 < t) (hdz : d < z)
    (hc : c ^ 2 = 1) (hx : x ^ 2 ≤ 120 * d * t) :
    c * x < z * Real.sqrt t := by
  have hp : 0 < d := by linarith only [hd]
  have hz := hp.trans hdz
  by_contra! he
  have hu := pow_le_pow_left₀ (by positivity : 0 ≤ z * Real.sqrt t) he 2
  rw [mul_pow, Real.sq_sqrt ht.le, mul_pow, hc, one_mul] at hu
  have hh := (mul_lt_mul_of_pos_right hd hp).trans
    (by rw [← sq]; exact pow_lt_pow_left₀ hdz hp.le (by decide : (2 : ℕ) ≠ 0))
  exact (mul_lt_mul_of_pos_right hh ht).not_ge (hu.trans hx)

/-- Use lower endpoint heights for an eventually increasing boundary. -/
theorem Follows.ae_below (hx : Follows P H s X) (hc : c ^ 2 = 1)
    {B : ℝ → ℝ} (hm : MonotoneOn B (Ici b))
    (hz : ∀ᶠ t in atTop, 1 ≤ B t) (hs : Summable (cost B)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => H.timePath X n ω) atTop atTop →
      ∀ᶠ n in atTop, c * H.scorePath s X n ω <
        B (H.timePath X n ω) * Real.sqrt (H.timePath X n ω) := by
  have he := hx.ae_epochs (Z := fun j => B (start j)) hc (start_top.eventually hz) hs
  filter_upwards [he, hx.ae_lil_upper] with ω hw hu ht
  have hh := coarse (hu ht) (fun n => H.time_ge X n ω)
  obtain ⟨i, hi⟩ := eventually_atTop.mp (hw.and ((start_top.eventually
    (eventually_ge_atTop b)).and (width_top.eventually (eventually_gt_atTop 120))))
  filter_upwards [hh, ht.eventually (eventually_ge_atTop (start i))] with n hn hn'
  obtain ⟨j, hj, h₁, h₂⟩ := cover hn'
  obtain ⟨hj', hb, hd⟩ := hi j hj
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (hm hb (hb.trans h₁) h₁) (Real.sqrt_nonneg _))
  rcases le_or_gt (B (start j)) (LogEpoch.width j) with h | h
  · exact hj' h n ⟨h₁, h₂⟩
  exact large_score_impossible hd (zero_lt_two.trans_le (H.time_ge X n ω)) h hc
    (hn j (h₂.le.trans (lt_add_one _).le))

end Rati.SLT.DiscountProbe.ProbePlan
