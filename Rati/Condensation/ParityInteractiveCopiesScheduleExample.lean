/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPeakSchedule
import Rati.Condensation.ParityInteractiveCopiesFractionExample

/-!
# First useful schedule lengths at fourteen percent
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure
namespace Uncertain

/-- At 14% noise the first strict improvement needs 38 uses under
the source prior or 20 uses with a completely unrestricted prior. -/
theorem fourteen (n : Noise) (h : n.p = 0.14) :
    threshold n (total 0) (disagreement n 0) ∈ Ioo (37 : ℝ) 38 ∧
    threshold n (total 1) (disagreement n 1) ∈ Ioo (19 : ℝ) 20 := by
  have z : Disclosure.bit.limit.p < n.p :=
    Disclosure.bit.bracket.2.trans (by norm_num [Disclosure.hi,h])
  have l : n.p ≤ heavy.limit.p :=
    le_trans (by norm_num [Disclosure.lo,h]) Disclosure.heavy.bracket.1.le
  have e : n.p = ((0.14 : ℚ) : ℝ) := by norm_num [h]
  have u := balanced_bracket (l := 0.15004) (r := 0.15005) e
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  norm_num at u
  rw [← after (order_limits.1.trans (order_limits.2.1.trans z)).le] at u
  have a := ratios_strict (by norm_num) u.1 ((rate_mem n).2.trans (by norm_num))
  have b := ratios_strict (rate_mem n).1 u.2 (by norm_num)
  rw [threshold_noisy,threshold_all,ite_eq_left l,ite_eq_left l]
  refine ⟨⟨lt_trans ?_ b.1,a.1.trans ?_⟩,⟨lt_trans ?_ b.2,a.2.trans ?_⟩⟩ <;>
    norm_num [longRatio,shortRatio]

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
