/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerValue

/-! # The price exactly at the limit of consistent prediction

An expensive action whose price times the spread error stays
between two positive constants leaves the risk fraction strictly
between zero and one. Faster growth can remove all relative value.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
open Asymptotics SignPrediction
variable {α β : ℝ} {C : ℕ → ℝ}
variable {δ γ p : ℝ} {F : ℕ → ℝ}
open ModelEffect Rati.Math
variable {a b : ℝ}

theorem PowerPanels.critical_price (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : Tendsto C atTop atTop) (ha : 0 < a) (hb : 0 < b)
    (ht : ∀ᶠ n in atTop, C n * precisionRate (1 + β - 4 * α) n ∈ Icc a b) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, relative S n (C n) ∈ Icc ε (1 - ε) := by
  refine h.price_interior hm (hc.eventually (eventually_gt_atTop 0)) (div_pos ha (by norm_num :
    (0 : ℝ) < 8)) (show 0 < 1 + b by positivity) ?_
  filter_upwards [hc.eventually (eventually_ge_atTop 2), ht,
    precisionRate_small (1 + β - 2 * α)] with n hn hu hv
  have hh := inv_le_one_of_one_le₀ (one_le_two.trans hn)
  have hp := zero_lt_two.trans_le hn
  have hi : C n / 8 ≤ spreadPenalty (C n) ∧ spreadPenalty (C n) ≤ C n := by
    rw [spreadPenalty, abs_of_nonneg (sub_nonneg.mpr (hh.trans (one_le_two.trans hn)))]
    constructor <;> linarith only [hh, hn, inv_pos.mpr hp]
  have hx := precisionRate_nonneg (1 + β - 4 * α) n
  unfold priceScale uncappedRate
  constructor
  · linarith only [hu.1, hv.1, mul_le_mul_of_nonneg_right hi.1 hx]
  exact add_le_add hv.2 ((mul_le_mul_of_nonneg_right hi.2 hx).trans hu.2)

theorem PowerPanels.full_above (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (ht : Tendsto (fun n => C n * precisionRate (1 + β - 4 * α) n) atTop atTop) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 1) := by
  have hp : ∀ᶠ n in atTop, 0 < C n := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact pos_of_mul_pos_left hn (precisionRate_nonneg _ _)
  rw [h.value_loss hm hp]
  exact tendsto_atTop_mono
    (fun n => mul_le_mul_of_nonneg_right (le_max_left _ _) (precisionRate_nonneg _ n)) ht

theorem PowerPanels.price_equals_precision (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hc : Tendsto C atTop atTop)
    (he : ∀ᶠ n in atTop, C n * precisionRate (1 + β - 4 * α) n = 1) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, relative S n (C n) ∈ Icc ε (1 - ε) :=
  h.critical_price hm hc one_pos one_pos (he.mono fun _ hn => ⟨hn.ge, hn.le⟩)

theorem PowerPanels.polynomial_boundary (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hd : 0 < δ) (he : 4 * α + 2 * δ = 1 + β) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, relative S n ((n : ℝ) ^ δ) ∈ Icc ε (1 - ε) := by
  refine h.price_equals_precision hm ((tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [precisionRate_growing (by linarith : 0 < 1 + β - 4 * α),
    show (1 + β - 4 * α) / 2 = δ by linarith, ← Real.rpow_add (by positivity),
    add_neg_cancel, rpow_zero]

theorem PowerPanels.log_boundary (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (he : 4 * α = 1 + β) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, relative S n (√(Real.log n)) ∈ Icc ε (1 - ε) := by
  have ht : Tendsto (fun n : ℕ => √(Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.price_equals_precision hm ht ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  rw [he, sub_self, precisionRate_critical, mul_inv_cancel₀ hn.ne']

theorem polynomial_price_diverges (hd : 0 < δ) (he : γ < 2 * δ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ δ * precisionRate γ n) atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rcases lt_trichotomy 0 γ with hg | hg | hg
  · have hp : 0 < δ + -(γ / 2) := by linarith
    refine ((tendsto_rpow_atTop hp).comp hn).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Function.comp_apply, precisionRate_growing hg,
      rpow_add (by positivity : 0 < (n : ℝ))]
  · have hl : Tendsto (fun n : ℕ => √(Real.log n) / (n : ℝ) ^ δ) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simp only [Real.sqrt_eq_rpow]
        exact (isLittleO_log_rpow_rpow_atTop (1 / 2) hd).tendsto_div_nhds_zero.comp hn
      filter_upwards [eventually_gt_atTop 1] with n hn'
      have ha : 1 < (n : ℝ) := by exact_mod_cast hn'
      exact div_pos (Real.sqrt_pos.mpr (Real.log_pos ha))
        (rpow_pos_of_pos (zero_lt_one.trans ha) _)
    rw [← hg]
    refine (tendsto_inv_nhdsGT_zero.comp hl).congr fun i => ?_
    simp only [Function.comp_apply, inv_div, precisionRate_critical, ← div_eq_mul_inv]
  simp only [precisionRate_finite hg, mul_one]
  exact (tendsto_rpow_atTop hd).comp hn

theorem log_price_diverges (hd : 1 / 2 < δ) :
    Tendsto (fun n : ℕ => (Real.log n) ^ δ * precisionRate 0 n) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : 0 < δ + -(1 / 2) := by linarith
  refine ((tendsto_rpow_atTop hh).comp ht).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, precisionRate_critical,
    rpow_add hn, Real.sqrt_eq_rpow, rpow_neg hn.le]

theorem PowerPanels.polynomial_above (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hd : 0 < δ) (he : 1 + β < 4 * α + 2 * δ) :
    Tendsto (fun n => relative S n ((n : ℝ) ^ δ)) atTop (𝓝 1) :=
  h.full_above hm (polynomial_price_diverges hd (by linarith))

theorem PowerPanels.log_above (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (he : 4 * α = 1 + β) (hd : 1 / 2 < δ) :
    Tendsto (fun n => relative S n ((Real.log n) ^ δ)) atTop (𝓝 1) := by
  apply h.full_above hm
  rw [he, sub_self]
  exact log_price_diverges hd

end Rati.SLT.DiscountProbe.FreshPanel
