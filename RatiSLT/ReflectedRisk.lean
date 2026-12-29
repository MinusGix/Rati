/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PairedTest
import RatiSLT.ScoreTransfer

/-! # A lower bound at two reflected populations

The separation term is limited by the best test of the pair.
The displacement term is limited by the endpoint cost.
Both estimates use the same reference score.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

theorem ScoreWindow.pair_sum (h : ScoreWindow P Z K G m M) (ht : t ∈ Icc 0 M)
    (hb : b ∈ Icc 0 M) (hd : 0 ≤ d) (f : A → Bool) :
    let X := normScore Z G
    let r := fun u => miss (P (localFraction G (m + u))) f - scoreCDF (P 0) X u
    b * (r t + r (-t)) ≤ M * (stepBand (P 0) X d t + stepBand (P 0) X d (-t)) +
      2 * b * (exp (localCeiling m M d) * miss (P 0) f + windowError K G m M) := by
  have ht' : |t| ≤ M := by rw [abs_of_nonneg ht.1]; exact ht.2
  have h₁ := h.transfer ht' hd f
  have h₂ := h.transfer (show |-t| ≤ M by rwa [abs_neg]) hd f
  have h₃ := mul_le_mul_of_nonneg_right hb.2
    (add_nonneg (stepBand_nonneg (P 0) (normScore Z G) hd t)
      (stepBand_nonneg (P 0) (normScore Z G) hd (-t)))
  dsimp only
  linarith only [h₃, mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hb.1]

theorem ScoreWindow.pair_lower (h : ScoreWindow P Z K G m M)
    (he : m = G * w + b) (hb : b ∈ Icc 0 M) (hd : 0 < d) (f : A → Bool)
    (ht : t ∈ Icc 0 M) :
    let X := normScore Z G
    scoreRisk (P 0) X b t + scoreRisk (P 0) X b (-t) ≤
      windowRisk P f G w m t + windowRisk P f G w m (-t) +
      2 * M * (stepBand (P 0) X d t + stepBand (P 0) X d (-t)) +
      (2 * (windowError K G m M / d) +
        2 * b * (exp (localCeiling m M d) * miss (P 0) f + windowError K G m M)) := by
  have ht' : |t| ≤ M := by rw [abs_of_nonneg ht.1]; exact ht.2
  have h₁ := h.pair_advantage ht hd f
  have h₂ := h.pair_sum ht hb hd.le f
  dsimp only at h₁ h₂ ⊢
  rw [windowRisk_hinge _ _ h.scale he (h.mem ht'),
    windowRisk_hinge _ _ h.scale he (h.mem (show |-t| ≤ M by rwa [abs_neg]))]
  unfold scoreRisk hingeLoss
  linarith only [h₁, h₂]

end Rati.SLT.Switch
