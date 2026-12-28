/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignPowers
import Rati.Learning.PassageRates

/-!
# Exact moment cutoffs for safe decisions

Fix the probability of ever making a mistake below one half. Even
a procedure that knows the critical speed cannot have finite mean
stopping time at any allowed signal, despite almost sure termination
being possible simultaneously at all nonzero critical signals.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SignTest

open Rati.Learning Classification BinaryEvidence Waiting SpeedBand MeasureTheory Filter
open scoped ENNReal Topology

variable {b x δ p q : ℝ} {D : Decision Bool Bool}

theorem critical_lower (hs : SafeAt D δ b) (hδ : δ < 1 / 2) (x : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (↑(n + 1) : ℝ) ^ (-(x ^ 2 / 2)) ≤ tail (path x (1 / 2)) D.answers n := by
  obtain ⟨c,hc,he⟩ := safe_lower hs hδ (path x (1 / 2))
  refine ⟨c * Real.exp (-(x^2/2)),by positivity, ?_⟩
  filter_upwards [he] with n hn
  refine le_trans ?_ hn
  rw [Real.rpow_def_of_pos (by positivity),mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.exp_le_exp]
  have h := cost_le (path x (1 / 2)) n
  rw [path_info,endpointStrength,strength_critical_cumulative] at h
  have ht := mul_le_mul_of_nonneg_left (harmonic_upper n) (sq_nonneg x)
  unfold logSize at ht
  linarith only [h,ht]

theorem critical_infinite (hs : SafeAt D δ b) (hδ : δ < 1 / 2) (hp : 0 < p)
    (he : x ^ 2 / 2 ≤ p) : D.answers.moment (actions (x, 1 / 2)) p = ∞ := by
  obtain ⟨c,hc,ht⟩ := critical_lower hs hδ x
  exact PrefixEvent.moment_of_tail_lower hp he hc ht

theorem critical_mean (hs : SafeAt D δ (1 / 2)) (hδ : δ < 1 / 2) (hx : |x| ≤ 1) :
    (∫⁻ s, PrefixEvent.elapsed (D.answers.first s) ∂actions (x, 1 / 2)) = ∞ := by
  have he : x ^ 2 / 2 ≤ 1 := by nlinarith only [sq_abs x,abs_nonneg x,hx]
  simpa only [PrefixEvent.moment, ENNReal.rpow_one] using critical_infinite hs hδ zero_lt_one he

theorem finite_energy_infinite (hs : SafeAt D δ b) (hδ : δ < 1 / 2) (hp : 0 < p)
    {u : ℕ → ℝ} (hu : Summable fun i => u i ^ 2) :
    D.answers.moment (streamLaw u) p = ∞ := by
  obtain ⟨c,hc,he⟩ := safe_lower hs hδ u
  let C := c * Real.exp (-(∑' i, u i ^ 2) / 2)
  have hC : 0 < C := mul_pos hc (Real.exp_pos _)
  refine PrefixEvent.moment_of_tail_lower hp hp.le hC ?_
  filter_upwards [he] with n hn
  rw [neg_zero,Real.rpow_zero,mul_one]
  refine le_trans ?_ hn
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [Real.exp_le_exp]
  have ht : Waiting.info u n ≤ ∑' i, u i ^ 2 :=
    hu.sum_le_tsum (Finset.range n) (fun i _ => sq_nonneg _)
  linarith only [ht,cost_le u n]

theorem moment_of_power (hp : 0 < p) (hpq : p < q) (u : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, q < surprise u D n / logSize n) :
    D.answers.moment (streamLaw u) p ≠ ∞ := by
  refine PrefixEvent.moment_of_tail_upper hp hpq (c := 1) ?_
  filter_upwards [h, logSize_atTop.eventually (eventually_gt_atTop 0)] with n hn hl
  change tail u D.answers n ≤ _
  rw [one_mul, Real.rpow_def_of_pos (by positivity)]
  have ht : 0 ≤ tail u D.answers n := measureReal_nonneg
  rcases ht.eq_or_lt with he|he
  · exact he.symm.le.trans (Real.exp_pos _).le
  rw [← Real.log_le_log_iff he (Real.exp_pos _),Real.log_exp]
  rw [lt_div_iff₀ hl] at hn
  unfold surprise logSize at hn
  linarith only [hn]

theorem critical_finite (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : x ≠ 0) (hx' : |x| ≤ 1)
    (hp : 0 < p) (he : p < x ^ 2 / 2) :
    (rule δ).answers.moment (actions (x, 1 / 2)) p ≠ ∞ := by
  obtain ⟨q,hq,ht⟩ := exists_between he
  exact moment_of_power hp hq _ ((critical_power hδ hδ' hx hx').eventually (lt_mem_nhds ht))

theorem slow_finite (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : x ≠ 0) (hx' : |x| ≤ 1)
    (hb : 0 ≤ b) (hb' : b < 1 / 2) (hp : 0 < p) :
    (rule δ).answers.moment (actions (x,b)) p ≠ ∞ :=
  moment_of_power hp (lt_add_one p) _
    ((slow_power hδ hδ' hx hx' hb hb').eventually (eventually_gt_atTop _))

/-- The exact cutoff even with the true speed supplied to the
learner. The sufficient rule works simultaneously for every speed. -/
theorem known_speed_iff (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : |x| ≤ 1)
    (hb : 0 ≤ b) (hp : 0 < p) :
    (∃ D : Decision Bool Bool, SafeAt D δ b ∧ D.answers.moment (actions (x,b)) p ≠ ∞) ↔
      x ≠ 0 ∧ (b < 1 / 2 ∨ b = 1 / 2 ∧ p < x ^ 2 / 2) := by
  constructor
  · rintro ⟨D,hs,he⟩
    have hn : ¬ finiteEnergy x b := fun hf =>
      he (finite_energy_infinite hs hδ' hp (path_summable.mpr hf))
    refine ⟨fun h => hn (Or.inl h), ?_⟩
    rcases (le_of_not_gt (show ¬ (1/2 : ℝ) < b from fun h => hn (Or.inr h))).lt_or_eq with h|h
    · exact Or.inl h
    subst b
    exact Or.inr ⟨rfl, lt_of_not_ge fun ht => he (critical_infinite hs hδ' hp ht)⟩
  rintro ⟨hn,h|⟨rfl,h⟩⟩
  · exact ⟨_,rule_safe hδ b,slow_finite hδ hδ' hn hx hb h hp⟩
  exact ⟨_,rule_safe hδ _,critical_finite hδ hδ' hn hx hp h⟩

theorem rule_iff (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : |x| ≤ 1)
    (hb : 0 ≤ b) (hp : 0 < p) :
    (rule δ).answers.moment (actions (x,b)) p ≠ ∞ ↔
      x ≠ 0 ∧ (b < 1 / 2 ∨ b = 1 / 2 ∧ p < x ^ 2 / 2) := by
  refine ⟨fun he => (known_speed_iff hδ hδ' hx hb hp).mp ⟨_,rule_safe hδ _,he⟩,?_⟩
  rintro ⟨hn,h|⟨rfl,h⟩⟩
  · exact slow_finite hδ hδ' hn hx hb h hp
  exact critical_finite hδ hδ' hn hx hp h

end Rati.SLT.DiscountProbe.Ages.SignTest
