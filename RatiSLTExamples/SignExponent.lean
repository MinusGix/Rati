/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignTail
import RatiSLTExamples.SignFair

/-!
# The optimal waiting exponent

At each nonzero signal through the critical speed, the negative log
probability of still waiting is asymptotic to the fair-to-true KL
divergence. The lower bound on waiting applies even to a learner
allowed to know the speed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SignTest

open Rati.Learning Classification BinaryEvidence Waiting SpeedBand MeasureTheory Filter Set
open scoped Topology

variable {b x δ : ℝ} {D : Decision Bool Bool}

theorem overhead_small : Tendsto (fun B => overhead B / B) atTop (𝓝 0) := by
  have he := (Real.tendsto_sqrt_atTop.inv_tendsto_atTop).sqrt
  rw [Real.sqrt_zero] at he
  change Tendsto (fun B : ℝ => Real.sqrt (Real.sqrt B)⁻¹) atTop (𝓝 0) at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    exact div_nonneg (Real.sqrt_nonneg _) (zero_le_one.trans hB)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
  have hp := zero_lt_one.trans_le hB
  rw [div_le_iff₀ hp, overhead]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (penalty_sqrt hB) hp.le).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]

theorem cost_top (hx : x ≠ 0) (hx' : |x| ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    Tendsto (Waiting.cost (path x b)) atTop atTop := by
  have ht := ((endpoint_atTop hb').const_mul_atTop (sq_pos_of_ne_zero hx)).const_mul_atTop
    curvature_pos
  refine tendsto_atTop_mono (fun n => ?_) ht
  simpa only [path_info] using cost_ge (path_bound hx' hb) n

theorem overhead_cost (hx : x ≠ 0) (hx' : |x| ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    Tendsto (fun n => overhead (endpointStrength b n) / Waiting.cost (path x b) n)
      atTop (𝓝 0) := by
  have he := (overhead_small.comp (endpoint_atTop hb')).div_const (curvature * x ^ 2)
  rw [zero_div] at he
  have hp := (cost_top hx hx' hb hb').eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [hp] with n hn using div_nonneg (Real.sqrt_nonneg _) hn.le
  filter_upwards [hp, eventually_ge_atTop 1] with n hn hn'
  have hu := cost_ge (path_bound hx' hb) n
  rw [path_info] at hu
  simp only [Function.comp_apply, div_div]
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
  · have h₁ := zero_lt_one.trans_le (endpoint_one hn' b)
    have h₂ := curvature_pos
    positivity
  exact le_trans (le_of_eq (by ring)) hu

def surprise (u : ℕ → ℝ) (D : Decision Bool Bool) (n : ℕ) :=
  -Real.log (tail u D.answers n)

theorem exponent (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : x ≠ 0) (hx' : |x| ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    Tendsto (fun n => surprise (path x b) (rule δ) n / Waiting.cost (path x b) n)
      atTop (𝓝 1) := by
  let u := path x b
  obtain ⟨c,hc,hl⟩ := safe_lower (rule_safe hδ b) hδ' u
  have ht := cost_top hx hx' hb hb'
  have hr := (overhead_cost hx hx' hb hb').const_mul (factor δ * |x|)
  rw [mul_zero] at hr
  have hd := (tendsto_const_nhds (x := Real.log c)).div_atTop ht
  have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hr
  have h₂ := (tendsto_const_nhds (x := (1 : ℝ))).sub hd
  rw [sub_zero] at h₁ h₂
  have hp := ht.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hl, hp, eventually_ge_atTop 1] with n hn hg hn'
    have ht' := Real.log_le_log (lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) hn)
      (rule_tail hδ hx hx' hb hb' hn')
    rw [Real.log_exp] at ht'
    rw [← mul_div_assoc, le_div_iff₀ hg, sub_mul, div_mul_cancel₀ _ hg.ne', one_mul]
    unfold surprise
    linarith only [ht']
  filter_upwards [hl, hp] with n hn hg
  have ht' := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hn
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at ht'
  rw [div_le_iff₀ hg, sub_mul, div_mul_cancel₀ _ hg.ne', one_mul]
  change -Real.log (tail u (rule δ).answers n) ≤ Waiting.cost u n - Real.log c
  linarith only [ht']

theorem stops (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hx : x ≠ 0) (hx' : |x| ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ 1 / 2) :
    ∀ᵐ s ∂actions (x,b), (rule δ).answers.first s < ⊤ := by
  let u := path x b
  let E := (rule δ).answers
  have ht := cost_top hx hx' hb hb'
  have he := exponent hδ hδ' hx hx' hb hb'
  have hs : Tendsto (surprise u (rule δ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (ht.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    filter_upwards [he.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)),
      ht.eventually (eventually_gt_atTop 0)] with n hn hg
    exact le_of_lt (by linarith only [(lt_div_iff₀ hg).mp hn])
  obtain ⟨c,hc,hl⟩ := safe_lower (rule_safe hδ b) hδ' u
  have hz : Tendsto (tail u E) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hs)).congr' ?_
    filter_upwards [hl] with n hn
    change Real.exp (- -Real.log (tail u E n)) = _
    rw [neg_neg, Real.exp_log ((mul_pos hc (Real.exp_pos _)).trans_le hn)]
  have hm : (streamLaw u).real E.ever = 1 :=
    sub_eq_zero.mp (tendsto_nhds_unique (tail_limit u E) hz) |>.symm
  suffices hg : ∀ᵐ s ∂streamLaw u, s ∈ E.ever from
    hg.mono fun s h => (E.first_lt_top s).mpr h
  rw [ae_iff]
  change streamLaw u E.everᶜ = 0
  have hr := congrArg ENNReal.ofReal hm
  rw [ofReal_measureReal, ENNReal.ofReal_one] at hr
  rw [prob_compl_eq_one_sub E.measurable_ever, hr, tsub_self]

end Rati.SLT.DiscountProbe.Ages.SignTest
