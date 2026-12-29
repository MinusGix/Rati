/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FrequencyLimits

/-! # The exact action frequency of an optimal rule

The approximation is additive in Fisher units. There is
no assumption that the gap between the prior-imposed
cutoff and the oracle has a limit or stays bounded.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {G m w U b : ℕ → ℝ} {K M d r s L : ℝ}
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, unitInterval → ProbDist (A n) ℝ}
    {Z : ∀ n, A n → ℝ} {f : ∀ n, A n → Bool}

theorem ScoredFamily.coarse (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hf : ∀ᶠ n in atTop, ProfileAt (P n) (f n) (G n) (w n) (U n) (m n)) :
    ∀ᶠ n in atTop, loss (P n) (f n) (G n ^ 2) (U n) (w n) ≤ 4 * m n ^ 2 := by
  obtain ⟨hs, ha⟩ := h.reference hm hf
  filter_upwards [hf, h.wide hm, hs.eventually_lt_const (by norm_num : (1 : ℝ) / 2 < 1),
    ha.eventually_lt_const zero_lt_one] with n hn hw h₁ h₂
  exact hn.coarse hw.continuous hw.scale ⟨hw.width, hw.center_mem.2⟩ h₁.le h₂.le

theorem ScoredFamily.frequency_limit (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hf : ∀ᶠ n in atTop, ProfileAt (P n) (f n) (G n) (w n) (U n) (m n)) :
    Tendsto (fun n => actionShift (P n) (f n) (G n) (m n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun d hd => ?_)
  have hh := half_pos hd
  have he := tendsto_exp_atTop.comp (((tendsto_pow_atTop
    (show 2 ≠ 0 by decide)).comp hm.grow).atTop_div_const zero_lt_two)
  have hx := (hm.frequency_error K hh).eventually_lt_const (half_lt_self hd)
  have ha := Metric.tendsto_nhds.mp (h.reference hm hf).2 d hd
  filter_upwards [hf, h.wide hm, h.coarse hm hf, hx, ha, he.eventually (eventually_ge_atTop 2),
    hm.grow.eventually (eventually_ge_atTop (d / 2))] with n hn hw hr hx' ha' he' hd'
  rw [Real.dist_eq, sub_zero, abs_lt] at ha' ⊢
  refine ⟨?_, (hn.center_order hw.continuous hw.scale hw.center_mem).trans_lt ha'.2⟩
  rcases hn.gap.eq_or_lt with heq|hlt
  · rw [centerRule, ite_eq_left heq] at ha'
    exact ha'.1
  exact neg_lt.mp ((hn.floor hw ⟨hh, hd'⟩ hlt he' hr).trans_lt hx')

end Rati.SLT.Switch
