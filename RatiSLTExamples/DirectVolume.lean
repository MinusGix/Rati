/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectVolume
import RatiSLT.SpikePowers

/-! # Direct alternatives in units of a fixed atom -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom

variable {r : ℝ} {F : ℝ → ℝ}

theorem directMoment_ratio (hr : 0 < r) (p : ℝ) (hf : 0 < F 0) :
    directMoment r p F = 2 ^ (p / 2) *
      Spike.cost (directPrior r) (weightedPrior (directPrior r)
        (fun x => localLoss x ^ (p / 2))) ProductModel.unitInterval (fun x => F x / F 0) := by
  simpa only [div_self hr.ne', Spike.movingCost, Spike.cost] using directMoment_prior hr r p hf

end Rati.SLT.DiscountProbe.Atom
