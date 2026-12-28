/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IteratedLog

/-! # Endpoints of fluctuations on individual histories

State endpoint results in terms of actual crossings. This avoids
extra boundedness assumptions when the conclusions are used to
compare decisions with prices.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {S T : ℕ → ℝ} {c t : ℝ}

structure UpperLimit (S : ℕ → ℝ) (a : ℝ) : Prop where
  eventual : ∀ b > a, ∀ᶠ n in atTop, S n < b
  frequent : ∀ b < a, ∃ᶠ n in atTop, b < S n

structure LowerLimit (S : ℕ → ℝ) (a : ℝ) : Prop where
  eventual : ∀ b < a, ∀ᶠ n in atTop, b < S n
  frequent : ∀ b > a, ∃ᶠ n in atTop, S n < b

theorem UpperLimit.limsup_eq (h : UpperLimit S c) : limsup S atTop = c := by
  have hu := isBoundedUnder_of_eventually_le
    ((h.eventual _ (lt_add_one _)).mono fun _ hn => hn.le)
  have hl : IsCoboundedUnder (· ≤ ·) atTop S := by
    refine ⟨c - 1, fun b hb => ?_⟩
    obtain ⟨_, h₁, h₂⟩ := ((h.frequent _ (sub_one_lt _)).and_eventually
      (eventually_map.mp hb)).exists
    exact h₁.le.trans h₂
  exact le_antisymm ((limsup_le_iff hl hu).mpr h.eventual) ((le_limsup_iff hl hu).mpr h.frequent)

theorem LowerLimit.liminf_eq (h : LowerLimit S c) : liminf S atTop = c := by
  have hl := isBoundedUnder_of_eventually_ge
    ((h.eventual _ (sub_one_lt _)).mono fun _ hn => hn.le)
  have hu : IsCoboundedUnder (· ≥ ·) atTop S := by
    refine ⟨c + 1, fun b hb => ?_⟩
    obtain ⟨_, h₁, h₂⟩ := ((h.frequent _ (lt_add_one _)).and_eventually
      (eventually_map.mp hb)).exists
    exact le_trans h₂ h₁.le
  exact le_antisymm ((liminf_le_iff hu hl).mpr h.frequent) ((le_liminf_iff hu hl).mpr h.eventual)

theorem UpperLimit.transfer (h : UpperLimit S c)
    (he : Tendsto (fun n => T n - S n) atTop (𝓝 0)) : UpperLimit T c := by
  constructor
  · intro b hb
    obtain ⟨d, hd, hd'⟩ := exists_between hb
    filter_upwards [h.eventual _ hd, he.eventually (gt_mem_nhds (sub_pos.mpr hd'))] with n hn ht
    linarith only [hn, ht]
  intro b hb
  obtain ⟨d, hd, hd'⟩ := exists_between hb
  exact ((h.frequent _ hd').and_eventually
    (he.eventually (lt_mem_nhds (sub_neg.mpr hd)))).mono fun n hn =>
      by linarith only [hn.1, hn.2]

theorem LowerLimit.transfer (h : LowerLimit S c)
    (he : Tendsto (fun n => T n - S n) atTop (𝓝 0)) : LowerLimit T c := by
  constructor
  · intro b hb
    obtain ⟨d, hd, hd'⟩ := exists_between hb
    filter_upwards [h.eventual _ hd', he.eventually (lt_mem_nhds (sub_neg.mpr hd))] with n hn ht
    linarith only [hn, ht]
  intro b hb
  obtain ⟨d, hd, hd'⟩ := exists_between hb
  exact ((h.frequent _ hd).and_eventually
    (he.eventually (gt_mem_nhds (sub_pos.mpr hd')))).mono fun n hn =>
      by linarith only [hn.1, hn.2]

namespace HasLIL

theorem flip (h : HasLIL S T) : HasLIL (fun n => -S n) T := by
  refine ⟨h.grow, ?_, h.neg, ?_⟩
  · simpa only [LILUpper, neg_sq] using h.upper
  simpa only [neg_neg] using h.pos

theorem above (h : HasLIL S T) (hc : c < Real.sqrt 2) :
    ∃ᶠ n in atTop, c < S n / lilScale (T n) := by
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt (Real.sqrt_pos.mpr zero_lt_two) hc)
  have he := (lilScale_top.comp h.grow).eventually (eventually_gt_atTop 0)
  exact ((h.pos b ⟨(max_lt_iff.mp hb).1, hb'⟩).and_eventually he).mono fun n hn =>
    (max_lt_iff.mp hb).2.trans ((lt_div_iff₀ hn.2).mpr hn.1)

theorem upper_limit (h : HasLIL S T) :
    UpperLimit (fun n => S n / lilScale (T n)) (Real.sqrt 2) := by
  refine ⟨fun c hc => ?_, fun _ => h.above⟩
  obtain ⟨b, hb, hb'⟩ := exists_between hc
  filter_upwards [h.upper.eventual hb,
    (lilScale_top.comp h.grow).eventually (eventually_gt_atTop 0)] with n hn ht
  exact ((div_le_iff₀ ht).mpr ((le_abs_self _).trans hn)).trans_lt hb'

theorem lower_limit (h : HasLIL S T) :
    LowerLimit (fun n => S n / lilScale (T n)) (-Real.sqrt 2) := by
  have he := h.flip.upper_limit
  constructor
  · intro b hb
    filter_upwards [he.eventual (-b) (lt_neg.mp hb)] with n hn
    rwa [neg_div, neg_lt_neg_iff] at hn
  intro b hb
  refine (he.frequent (-b) (neg_lt.mp hb)).mono fun n hn => ?_
  rwa [neg_div, neg_lt_neg_iff] at hn

theorem loglog_top (h : HasLIL S T) :
    Tendsto (fun n => Real.log (Real.log (T n))) atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h.grow)

theorem square_limit (h : HasLIL S T) :
    UpperLimit (fun n => S n ^ 2 / T n / Real.log (Real.log (T n))) 2 := by
  have ht := (h.grow.eventually (eventually_gt_atTop 0)).and
    (h.loglog_top.eventually (eventually_gt_atTop 0))
  constructor
  · intro b hb
    obtain ⟨d, hd, hd'⟩ := exists_between hb
    filter_upwards [ht, h.upper d hd] with n hn hu
    rw [div_div, div_lt_iff₀ (mul_pos hn.1 hn.2), ← mul_assoc]
    exact hu.trans_lt (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hd' hn.1) hn.2)
  intro b hb
  obtain ⟨d, hd, hd'⟩ := exists_between (max_lt zero_lt_two hb)
  have hp := (max_lt_iff.mp hd).1
  have hq := (max_lt_iff.mp hd).2
  have he := h.pos (Real.sqrt d) ⟨Real.sqrt_pos.mpr hp, Real.sqrt_lt_sqrt hp.le hd'⟩
  refine (he.and_eventually ht).mono fun n hn => hq.trans ?_
  have hs := pow_lt_pow_left₀ hn.1
    (mul_nonneg (Real.sqrt_nonneg _) (lilScale_nonneg _)) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow, Real.sq_sqrt hp.le, lilScale, Real.sq_sqrt (mul_nonneg hn.2.1.le hn.2.2.le)] at hs
  rwa [div_div, lt_div_iff₀ (mul_pos hn.2.1 hn.2.2)]

end HasLIL

end Rati.Learning
