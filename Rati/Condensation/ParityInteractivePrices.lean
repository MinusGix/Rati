/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOnePhase
import Rati.Condensation.ParityInteractiveCollapse

/-!
# The complete price curve in the number of public messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise)

/-- Adding a separate sender to a single message first helps at
the separate threshold. A one-mark protocol cannot supply the two
nontrivial balanced marks required above it. -/
theorem separate_gain :
    Parallel.value n < price n 1 ↔ Parallel.threshold.p < n.p := by
  constructor
  · intro lt
    exact (Parallel.saving_iff n).mp (lt.trans_le
      ((OneWay.formula n).trans_le (min_le_left _ _)))
  intro h
  by_contra! bad
  obtain ⟨q,k,e⟩ := (OneWay.minimum n).1
  rcases k.2.eq_or_lt with rfl|l
  · rw [← e,OneWay.bit] at bad
    exact ((Parallel.saving_iff n).mpr h).not_ge bad
  have cheap := maxExcess_le.mp (((OneWay.cost_eq n k).trans e).trans_le bad)
  have z := (Parallel.balanced_widths n l zero_lt_one cheap).2.1
  exact (balanced_mem n).1.ne z

/-- All message counts in one formula. The two or more message
case uses the short information curve with its full-reply cap. -/
theorem prices (d : ℕ) :
    price n d = if d = 0 then Weak.information n else if d = 1 then
      min (binEntropy n.p) (side n.p (OneWay.mark n)) else Dialogue.value n := by
  match d with
  | 0 => exact OneWay.silence n
  | 1 => exact OneWay.formula n
  | k + 2 => exact (reply_iff n).mpr (by omega)

/-- The second message helps for every noise. A third cannot help
unless the mask laws are constrained. -/
theorem drops (d : ℕ) : price n (d+1) < price n d ↔ d < 2 := by
  match d with
  | 0 => exact iff_of_true (OneWay.gain n) (by decide)
  | 1 => exact iff_of_true (reply_gain n) (by decide)
  | k + 2 =>
    rw [(reply_iff n).mpr (by omega : 2 ≤ k+2+1),(reply_iff n).mpr (by omega : 2 ≤ k+2)]
    exact iff_of_false (lt_irrefl _) (by omega)

end Rati.Condensation.NoisyParity.Masks.Interactive
