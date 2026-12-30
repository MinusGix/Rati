/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpread
import Rati.LogicalInduction.EffectiveSpreadBound
import Rati.LogicalInduction.EffectiveReaderClock

/-!
# Sampling paired-price markets on increasing clocks

Each sampled prefix incurs only a subset of the original losses.
An adaptive policy on the sampled stream can trade on precisely
those dates in the original stream, with the same profits there.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {claim : ℕ → Φ}

theorem BoundedLoss.subseq (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    {t : ℕ → ℕ} (inc : StrictMono t) :
    BoundedLoss (Reader.Clock.stream W inc) eval (claim ∘ t) := by
  obtain ⟨L, pos, bound⟩ := cap
  refine ⟨L, pos, fun n w hw => ?_⟩
  have sub : (range (n + 1)).image t ⊆ range (t n + 1) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (inc.monotone (Nat.le_of_lt_succ (mem_range.mp hj))))
  have nonneg (i) : 0 ≤ 1 - eval w (claim i) :=
    sub_nonneg.mpr (unit w (W.anti (Nat.zero_le (t n)) hw) _).2
  have le : (∑ i ∈ (range (n + 1)).image t, (1 - eval w (claim i))) ≤ L :=
    (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => nonneg i).trans (bound (t n) w hw)
  rw [sum_image inc.injective.injOn] at le
  exact le

/-- An ordinary policy is a reader without tests. Delaying this reader
preserves its orders on the selected dates and skips all other dates. -/
theorem on_clock {t : ℕ → ℕ} (inc : StrictMono t) (r : Adaptive.Policy (Option Φ)) :
    ∃ q : Adaptive.Policy (Option Φ), ∀ P : Market (Option Φ) ℚ,
      ExploitsStream (worlds (Reader.Clock.stream W inc)) (pay eval) (P ∘ t)
          (r.toTrader (P ∘ t)) →
        ExploitsStream (worlds W) (pay eval) P (q.toTrader P) := by
  let R := Reader.ofPolicy Empty r
  let D := Reader.Clock.delay inc R
  let q : Adaptive.Policy (Option Φ) :=
    ⟨fun n h => D.orders n h ∅, fun n h => D.rank n h ∅⟩
  let test : Empty → ℚ → Bool := fun _ _ => false
  let base : ℕ → Option Φ := fun _ => none
  refine ⟨q, fun P hit => ?_⟩
  have same : D.trade test base P = q.toTrader P := by
    funext n
    simp [Reader.trade, Reader.choose, Reader.pattern, test, q, Adaptive.Policy.toTrader]
  rw [← same]
  exact (Reader.Clock.exploits_iff inc R test base P (worlds W) (pay eval)).mpr hit

end Rati.LogicalInduction.Universal.Effective.Spread
