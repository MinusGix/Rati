/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPrediction
import Rati.Condensation.ParityInteractiveCopiesProfiles
import Rati.Condensation.ParityInteractiveCopiesMixtures

/-!
# A distinction visible only to a deterministic decoder
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {i : Binary.Report}

theorem split_allows (a : Allowed n .split) :
    Allowed n .bit ∧ Allowed n .rare ∧ Allowed n .heavy := by
  rw [allowed_iff] at a
  rw [allowed_iff,allowed_iff,allowed_iff]
  obtain ⟨_,s,b,_⟩ := order_limits
  exact ⟨⟨a.1,a.2.trans s.le⟩,a.1,a.1,a.2.trans (s.trans b).le⟩

/-- The same two protocols, with the same optimal price on the
same source. Every randomized decision law on the bits transfers
both ways. A single deterministic binary rule has strictly more
options if the disagreement is split by coin face. -/
theorem split_choice (a : μ.p i.2 = rate n) (b : Allowed n .split) :
    let r := record i .split
    let t := record i .bit
    maxExcess (raw n μ r) = value n ∧ maxExcess (raw n μ t) = value n ∧
      (Dialogue.signal μ μ r).decisions = (Dialogue.signal μ μ t).decisions ∧
      ∃ e : Bool → ℝ, (∃ d, ∀ j, (law n μ μ).error (parity j) r d ≤ e j) ∧
        ¬∃ d, ∀ j, (law n μ μ).error (parity j) t d ≤ e j := by
  have p := a.trans_lt (rate_mem n).2
  refine ⟨(price_iff a).mpr b,(price_iff a).mpr (split_allows b).1,?_,?_⟩
  · rw [Rati.Learning.Channel.decisions_eq,record_order p,record_order p]
    simp [Mode.covers]
  have h := record_errors a .split
  have k := record_errors a .bit
  have z : errors n .bit ⊂ errors n .split :=
    split_strict n ⟨(rate_mem n).1,(rate_mem n).2.trans (by norm_num)⟩
  obtain ⟨e,x,y⟩ := Set.not_subset.mp z.2
  refine ⟨e,(h.feasible_iff e).mpr ⟨e,x,le_rfl⟩,fun w => ?_⟩
  obtain ⟨f,u,v⟩ := (k.feasible_iff e).mp w
  exact y ((h.minimal (z.1 u) x v) ▸ u)

/-- The distinction disappears if the decoder has its own
randomness. This also gives all the simultaneous caps explicitly. -/
theorem split_random (a : μ.p i.2 = rate n) (m : Mode) (h : m = .bit ∨ m = .split)
    (b : Bool → ℝ) :
    (∃ G, ∀ j, (law n μ μ).mixedError (parity j) (record i m) G ≤ b j) ↔
      ∃ t ∈ Icc 0 (n.p * rate n / 2), shift (Binary.baseError n.p (rate n)) t ≤ b := by
  have g := record_errors a m
  have p : m ≠ .full := by rcases h with rfl|rfl <;> decide
  rw [errors,ite_eq_right p] at g
  rw [random_caps g (unit n)]
  rcases h with rfl|rfl
  · rw [width_bit]
  rw [width_split]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
