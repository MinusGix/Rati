/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Market

/-!
# A cap on guaranteed gains

After a fixed starting date, a trader risking one unit cannot secure
arbitrarily large profits in every surviving world. The cap applies to
all finite histories of orders, including ones chosen noncomputably.
-/

namespace Rati.LogicalInduction.Universal.Effective

/-- Cap the profit that a trader can guarantee over the worlds at a
terminal date while respecting a unit loss limit through that date. -/
def Guaranteed {Φ World : Type*} (W : WorldStream World) (eval : World → Φ → ℚ)
    (P : Market Φ ℚ) : Prop :=
  ∃ s : ℕ, ∃ K : ℚ, 1 ≤ K ∧ ∀ T : Trader Φ ℚ, (∀ t < s, T t = 0) →
    ∀ n : ℕ, (∀ i ≤ n, ∀ w ∈ W.atDay i, -1 ≤ worldProfit P eval T w i) →
    ∀ d : ℚ, (∀ w ∈ W.atDay n, d ≤ worldProfit P eval T w n) → d ≤ K

end Rati.LogicalInduction.Universal.Effective
