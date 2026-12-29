/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.QuantileScale

/-! # Exact thresholds for a clipped random cost

Two-sided stochastic order suffices to recognize the zero
limit. The converse at the cap also requires positive
probability arbitrarily far below the typical scale.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Filter Set
open scoped Topology

variable {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {Q : ∀ n, ProbDist (Y n) ℝ}
    {z : ∀ n, Y n → ℝ} {a : ℝ}
    {r C : ℕ → ℝ}
    {u : ℝ}

theorem QuantileScale.clipped_lower (h : QuantileScale Q z r)
    (hz : ∀ᶠ n in atTop, ∀ y, 0 ≤ z n y) (ha : 0 < a) (hu : 0 < u) :
    ∃ d > (0 : ℝ), ∀ᶠ n in atTop, u ≤ r n →
      d ≤ (Q n).expect (fun y => min a (z n y)) := by
  obtain ⟨b, hb, ht⟩ := h.lower _ (show (0 : ℝ) < 1/2 by norm_num)
  let c := min a (b * u)
  have hc : 0 < c := lt_min ha (mul_pos hb hu)
  refine ⟨c/2, half_pos hc, ?_⟩
  filter_upwards [ht, hz] with n hn hz' hr
  have he : c ≤ (Q n).expect (fun y => min a (z n y)) +
      c * (Q n).chance (fun y => z n y ≤ b * r n) := by
    rw [chance, ← expect_const_mul, ← expect_add]
    refine ((Q n).expect_const c).symm.le.trans ((Q n).expect_mono fun y => ?_)
    split
    · rw [mul_one]
      exact le_add_of_nonneg_left (le_min ha.le (hz' y))
    rename_i h'
    rw [mul_zero, add_zero]
    exact min_le_min le_rfl ((mul_le_mul_of_nonneg_left hr hb.le).trans (le_of_not_ge h'))
  linarith only [he, mul_le_mul_of_nonneg_left hn hc.le]

theorem SmallValues.clipped_upper (h : SmallValues Q z r) (ha : 0 < a) (hu : 0 < u) :
    ∃ d > (0 : ℝ), ∀ᶠ n in atTop, r n ≤ u →
      (Q n).expect (fun y => min a (z n y)) ≤ a - d := by
  let b := a / 2 / u
  have hb : 0 < b := div_pos (half_pos ha) hu
  obtain ⟨d, hd, ht⟩ := h _ hb
  refine ⟨a / 2 * d, by positivity, ?_⟩
  filter_upwards [ht] with n hn hr
  have he : (Q n).expect (fun y => min a (z n y)) +
      a / 2 * (Q n).chance (fun y => z n y ≤ b * r n) ≤ a := by
    rw [chance, ← expect_const_mul, ← expect_add]
    refine ((Q n).expect_mono (g := fun _ => a) fun y => ?_).trans_eq ((Q n).expect_const _)
    split
    · rename_i hh
      rw [mul_one]
      have hu' := (hh.trans (mul_le_mul_of_nonneg_left hr hb.le)).trans_eq
        (show b * u = a/2 from div_mul_cancel₀ _ hu.ne')
      linarith only [hu', min_le_right a (z n y)]
    rw [mul_zero, add_zero]
    exact min_le_left _ _
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hn (half_pos ha).le)).trans he)

theorem QuantileScale.clipped_zero (h : QuantileScale Q z r)
    (hz : ∀ᶠ n in atTop, ∀ y, 0 ≤ z n y) (ha : 0 < a) :
    Tendsto (fun n => (Q n).expect (fun y => min a (z n y))) atTop (𝓝 0) ↔
      Tendsto r atTop (𝓝 0) := by
  constructor
  · intro ht
    refine tendsto_order.mpr ⟨fun _ hu => h.pos.mono (fun _ hi => hu.trans hi), fun u hu => ?_⟩
    obtain ⟨d, hd, hh⟩ := h.clipped_lower hz ha hu
    filter_upwards [ht.eventually (gt_mem_nhds hd), hh] with n hn he
    exact lt_of_not_ge (fun hg => hn.not_ge (he hg))
  intro ht
  rw [clipped_zero_iff ha hz]
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun n =>
    hb.trans_le ((Q n).chance_nonneg _), fun δ hδ => ?_⟩
  obtain ⟨b, hb, hu⟩ := h.upper _ (half_pos hδ)
  filter_upwards [hu, ht.eventually (gt_mem_nhds (div_pos hε hb))] with n hn he
  exact (((Q n).chance_mono (fun _ h' =>
    ((lt_div_iff₀' hb).mp he).le.trans h')).trans hn).trans_lt (half_lt_self hδ)

theorem QuantileScale.clipped_cap (h : QuantileScale Q z r)
    (hs : SmallValues Q z r) (hz : ∀ᶠ n in atTop, ∀ y, 0 ≤ z n y) (ha : 0 < a) :
    Tendsto (fun n => (Q n).expect (fun y => min a (z n y))) atTop (𝓝 a) ↔
      Tendsto r atTop atTop := by
  constructor
  · intro ht
    refine tendsto_atTop.2 fun u => ?_
    obtain ⟨d, hd, hh⟩ := hs.clipped_upper ha (zero_lt_one.trans_le (le_max_right u 1))
    filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self a hd)), hh] with n hn he
    exact le_of_not_ge fun hg => hn.not_ge (he (hg.trans (le_max_left u 1)))
  intro ht
  rw [clipped_cap_iff ha hz]
  intro ε hε
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun n =>
    hb.trans_le ((Q n).chance_nonneg _), fun δ hδ => ?_⟩
  obtain ⟨b, hb, hl⟩ := h.lower _ (half_pos hδ)
  filter_upwards [hl, (ht.const_mul_atTop hb).eventually (eventually_ge_atTop a)] with n hn he
  exact (((Q n).chance_mono (fun _ h' =>
    h'.trans ((sub_le_self a hε.le).trans he))).trans hn).trans_lt (half_lt_self hδ)

end Rati.Learning.ProbDist
