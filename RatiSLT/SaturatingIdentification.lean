/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SaturatingLearning

/-! # Sharp identification criterion for a saturating response

A single learner works for every reward in [-1,1] and every positive
amplitude iff the fourth powers of the inputs have infinite sum
under every nonzero reward on paths where the inputs vanish. At
zero reward the sum of squares suffices and follows automatically.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {ω : Ω} {H : ProbePlan} {s : Stream}
    {p q x y w z : ℝ} {d : ℕ → ℝ}

def learnsReward (H : ProbePlan) (e : ∀ n, Row n → ℝ) :=
  ∀ x y, |x| ≤ 1 → 0 < y → ∀ᵐ s ∂(plan H x y).actionLaw 1,
    Tendsto (H.inputs coord s) atTop (𝓝 0) →
      Tendsto (fun n => e n (history coord n s)) atTop (𝓝 x)

def sufficientStrength (H : ProbePlan) :=
  ∀ x y, |x| ≤ 1 → 0 < y → x ≠ 0 → ∀ᵐ s ∂(plan H x y).actionLaw 1,
    Tendsto (H.inputs coord s) atTop (𝓝 0) → visible (H.inputs coord s) 2

theorem same_product_overlap (hd : Tendsto (H.inputs coord s) atTop (𝓝 0))
    (he : x * y = z * w) (hv : ¬ visible (H.inputs coord s) 2) :
    s ∈ (plan H x y).overlapSet 1 (plan H z w) 1 :=
  (curve_overlap hd).mpr ⟨fun _ => he, fun h => (hv h).elim⟩

theorem learnsReward.necessary {e : ∀ n, Row n → ℝ} (h : learnsReward H e) :
    sufficientStrength H := by
  intro x y hx hy hn
  have hx' : |x / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    linarith
  have hy' : 0 < 2 * y := by positivity
  have ht := transfer_overlap (h (x / 2) (2 * y) hx' hy') (plan H x y) 1
  filter_upwards [h x y hx hy, ht] with s hs hs' hd
  by_contra hv
  have he := tendsto_nhds_unique (hs hd)
    (hs' (same_product_overlap hd (by ring : x * y = x / 2 * (2 * y)) hv) hd)
  exact hn (by linarith)

theorem sufficientStrength.first (h : sufficientStrength H) (x y : ℝ) :
    ∀ᵐ s ∂(plan H x y).actionLaw 1, Tendsto (H.inputs coord s) atTop (𝓝 0) →
      visible (H.inputs coord s) 1 := by
  have he := h 1 1 (by norm_num) zero_lt_one one_ne_zero
  filter_upwards [transfer_overlap he (plan H x y) 1] with s hs hd
  by_contra hv
  have ho : s ∈ (plan H x y).overlapSet 1 (plan H 1 1) 1 := by
    apply (curve_overlap hd).mpr
    exact ⟨fun h₁ => (hv h₁).elim, fun h₂ => (hv (h₂.lower hd (by decide))).elim⟩
  exact hv ((hs ho hd).lower hd (by decide))

theorem sufficientStrength.learns (h : sufficientStrength H) : learnsReward H (rewardFit H) := by
  intro x y hx hy
  by_cases hn : x = 0
  · subst x
    filter_upwards [h.first 0 y, zero_test ((plan H 0 y).follows_actionLaw 1)] with s hv hs hd
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hs hd (hv hd)] with n hh
    exact (ite_eq_left (hh.mpr (zero_mul y))).symm
  filter_upwards [h x y hx hy hn, reward_limit ((plan H x y).follows_actionLaw 1) hy.ne']
    with s hv hs hd
  exact hs hd (hv hd)

theorem learnsReward_iff : (∃ e, learnsReward H e) ↔ sufficientStrength H :=
  ⟨fun ⟨_, h⟩ => h.necessary, fun h => ⟨_, h.learns⟩⟩

end Rati.SLT.DiscountProbe.Saturating
