/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ActionShift

/-! # Calibration from the exact lower bound

A rule attaining the half-unit limit must have high-action
frequency equal to the center up to a vanishing error in
Fisher units. This applies to approximate optimizers too.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {G m w U b : ℕ → ℝ} {K M d r s L : ℝ}
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, unitInterval → ProbDist (A n) ℝ}
    {Z : ∀ n, A n → ℝ} {f : ∀ n, A n → Bool}

theorem CubicRange.mem (hm : CubicRange G m) :
    ∀ᶠ n in atTop, m n ∈ Icc 0 (G n) := by
  filter_upwards [hm.grow.eventually (eventually_ge_atTop 0),
    hm.eventually_linear 1] with n hn he
  exact ⟨hn, by rwa [one_mul] at he⟩

theorem ScoredFamily.offset_lower (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hu : ∀ᶠ n in atTop, 0 ≤ U n) (f : ∀ n, A n → Bool) (hr : r < 1 / 2) (d : ℝ) :
    ∀ᶠ n in atTop, r < loss (P n) (f n) (G n ^ 2) (U n) (m n / G n) +
      d ^ 2 / 2 - d * actionShift (P n) (f n) (G n) (m n) := by
  filter_upwards [h.lower (hm.add d) hu f hr, h.continuous, hm.mem, (hm.add d).mem,
    hm.info.eventually (eventually_gt_atTop 0)] with n hl hc hn hd hg
  rwa [← loss_at_offset hc _ hg hn hd]

theorem ScoredFamily.calibration (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hu : ∀ᶠ n in atTop, 0 ≤ U n)
    (hf : Tendsto (fun n => loss (P n) (f n) (G n ^ 2) (U n) (m n / G n))
      atTop (𝓝 (1 / 2))) :
    Tendsto (fun n => actionShift (P n) (f n) (G n) (m n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun d hd => ?_)
  have hr : (1 : ℝ) / 2 - d ^ 2 / 4 < 1 / 2 := sub_lt_self _ (by positivity)
  have hs : (1 : ℝ) / 2 < 1 / 2 + d ^ 2 / 4 := lt_add_of_pos_right _ (by positivity)
  filter_upwards [h.offset_lower hm hu f hr d, h.offset_lower hm hu f hr (-d),
    hf.eventually_lt_const hs] with n h₁ h₂ h₃
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor <;> apply (mul_lt_mul_iff_right₀ hd).mp <;> linarith only [h₁, h₂, h₃]

theorem ScoredFamily.center_action (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hu : ∀ᶠ n in atTop, 0 ≤ U n) (he : ∀ᶠ n in atTop, U n ≤ m n ^ 2 / 2)
    (hf : ∀ᶠ n in atTop, Optimal (P n) (f n) (G n ^ 2) (U n) (m n / G n)) :
    Tendsto (fun n => actionShift (P n) (f n) (G n) (m n)) atTop (𝓝 0) :=
  h.calibration hm hu (h.center_limit hm hu he hf)

end Rati.SLT.Switch
