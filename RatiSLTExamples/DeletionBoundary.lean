/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.DirectionalEntropy

/-! # Resolving the boundary for almost enough budget to remove the spike

Leave a shortfall of the center mass times exp(−a T).
The candidate-first ratio moves continuously through
its entire range. The center-first ratio is still one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
open BinaryEntropy
open scoped ENNReal
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}
variable {X E : ℕ → ℝ} {x l : ℝ} {A : ℕ → Set ℝ} {F : ℕ → Set unitInterval}

def deletionBudget (S : Schedule) (P : ℕ → unitInterval) (a : ℝ) (n : ℕ) :=
  -log (1 - (P n).val) - (P n).val * exp (-a * rootLog S n)

theorem WindowOdds.deletion_bounds (hp : WindowOdds S P x) (hs : Pooled S 1)
    (hx : x < 0) (ha : 0 < a) :
    ∀ᶠ n in atTop, deletionBudget S P a n ∈ Icc ((P n).val / 2) (2 * (P n).val) := by
  have ht := rootLog_top hs
  have he := (LogRate.exponential ht (-a)).vanishes ht (neg_neg_of_pos ha)
  filter_upwards [small_mass ht (hp.mass_log hs hx) hx, he.eventually_lt_const
    (half_pos one_pos)] with n hn hh
  have hu := zero_cost hn.1 hn.2
  unfold deletionBudget
  exact ⟨by linarith only [hu.1, mul_le_mul_of_nonneg_left hh.le hn.1.1.le],
    (sub_le_self _ (mul_nonneg hn.1.1.le (exp_pos _).le)).trans hu.2⟩

theorem AtOffset.deletion_boundary (h : AtOffset S C u) (hp : WindowOdds S P x)
    (hx : x < 0) (ha : 0 < a) :
    let E := deletionBudget S P a
    SharpFactor S C (forwardRule S C P E) (forwardBall P E)
      (windowPenalty (u + x) / windowPenalty (u + (x - a))) ∧
    SharpFactor S C (reverseRule S C P E) (reverseBall P E) 1 := by
  intro E
  have ht := rootLog_top h.pooled
  have hm := hp.mass_log h.pooled hx
  have hh := hp.deletion_bounds h.pooled hx ha
  have hr : LogRate (rootLog S) E x := (hm.div_fixed ht zero_lt_two).squeeze
    (hm.mul_fixed ht zero_lt_two) ht hh
  constructor
  · have hd : LogRate (rootLog S) (fun n => deficit (P n).val (E n)) (x - a) := by
      rw [sub_eq_add_neg]
      refine (hm.mul (LogRate.exponential ht (-a))).congr ?_
      filter_upwards [hm.positive] with n hn
      unfold E
      rw [deficit, deletionBudget, sub_sub_cancel, max_eq_left (mul_pos hn (exp_pos _)).le]
    have hf := h.forward_factor hp hx hr hx (hd.protectedRate ht u)
    rwa [max_self, penalty_clip, penalty_clip] at hf
  have he : Tendsto (fun n => E n / (P n).val / rootLog S n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop ht)
    · filter_upwards [hr.positive, hm.positive, ht.eventually (eventually_gt_atTop 0)]
        with n hn hg he using (div_pos (div_pos hn hg) he).le
    filter_upwards [hh, hm.positive, ht.eventually (eventually_gt_atTop 0)] with n hn hg he
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hg).mpr hn.2) he.le
  have hg := h.reverse_finite hp hx hr he
  rwa [sub_zero, div_self (windowPenalty_pos _).ne'] at hg

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
