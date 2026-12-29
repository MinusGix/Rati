/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibratedLoss
import Rati.Learning.LikelihoodOrder

/-! # Gain from predicting high on a given data record

The signed gain includes both the endpoint premium and the
continuous margin. An optimizer obeys the sign test at each
record, with either action allowed when the gain is zero.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

def gain (P : unitInterval → ProbDist A ℝ) (B U w : ℝ) (i : A) :=
  (exp U - 1) * P 0 i + B * ∫ v : unitInterval, (w - v.val) * P v i

theorem accept_flip (p : ProbDist A ℝ) (hi : f i = false) (hj : g i = true)
    (hh : ∀ j, j ≠ i → f j = g j) :
    accept p g - accept p f = p i := by
  rw [accept, accept, ProbDist.expect, ProbDist.expect, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i]
  · simp [hi, hj]
  · intro j _ h
    simp [hh j h]
  simp

theorem gain_eq (hc : ∀ i, Continuous fun u => P u i) (hi : f i = false) (hj : g i = true)
    (hh : ∀ j, j ≠ i → f j = g j) (B U w : ℝ) :
    gain P B U w i = loss P f B U w - loss P g B U w := by
  have he : miss (P 0) f - miss (P 0) g = P 0 i := by
    linarith only [accept_add_miss (P 0) f, accept_add_miss (P 0) g, accept_flip (P 0) hi hj hh]
  have ht : (∫ v : unitInterval, (w - v.val) * P v i) =
      (∫ v, cutRisk P f w v) - ∫ v, cutRisk P g w v := by
    rw [← integral_sub
      ((cutRisk_continuous hc w f).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((cutRisk_continuous hc w g).integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only
    rw [cutRisk_affine, cutRisk_affine]
    change _ = max (w - v.val) 0 + (v.val - w) * accept (P v) f -
      (max (w - v.val) 0 + (v.val - w) * accept (P v) g)
    rw [← accept_flip (P v) hi hj hh]
    ring
  rw [gain, ht, ← he, loss, loss]
  ring

theorem Optimal.gain_sign (hf : Optimal P f B U w)
    (hc : ∀ i, Continuous fun u => P u i) (i : A) :
    (f i = false → gain P B U w i ≤ 0) ∧ (f i = true → 0 ≤ gain P B U w i) := by
  classical
  constructor
  · intro hi
    rw [gain_eq hc hi (Function.update_self i true f)
      (fun _ hj => (Function.update_of_ne hj _ _).symm)]
    exact sub_nonpos.mpr (hf _)
  intro hi
  rw [gain_eq hc (Function.update_self i false f) hi (fun _ hj => Function.update_of_ne hj _ _)]
  exact sub_nonneg.mpr (hf _)

end Rati.SLT.Switch
