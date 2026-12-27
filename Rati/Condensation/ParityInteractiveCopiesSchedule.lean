/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesLottery
import Rati.Learning.Rounding

/-!
# Deterministically scheduling the reply for repeated use
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning Disclosure
namespace Uncertain

/-- The same task and prior apply in each round. The schedule is
fixed in advance, and the observer knows the reply rule at each
position. No draw is added to a conversation. -/
def Scheduled {N : ℕ} [NeZero N] (n : Noise) (μ : Law Bool) (i : Binary.Report)
    (W : Priors) (s : Fin N → Mode) (ε : ℝ) :=
  LotteryGuarantee n μ i W (Choice.frequency s) ε

/-- A schedule first improves on a single repeated reply at the
smallest integer strictly above this ratio. -/
def threshold (n : Noise) (t d : ℝ) := (losses n t d).2 / (losses n t d).1

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {W : Priors} {t d : ℝ}
  (h : Range n i W t d) (e : μ.p i.2 = rate n) (z : Disclosure.bit.limit.p < n.p)

include h e z

theorem pair_losses : Choice.Pair (menu n) (tasks μ i W) (mark n) .both
    (losses n t d).1 (losses n t d).2 := by
  rw [losses_eq]
  exact pair z h e

/-- Price-optimal deterministic replies, scheduled across N rounds,
achieve the rounded value. Every allowed schedule obeys the bound. -/
theorem schedule_game (N : ℕ) [NeZero N] :
    let a := (losses n t d).1
    let b := (losses n t d).2
    IsLeast {ε | ∃ s : Fin N → Mode, Scheduled n μ i W s ε} (Choice.rounded a b N) ∧
    Choice.rounded a b N ≤ (1 + 1/(N : ℝ))*Choice.risk a b ∧
    (Choice.rounded a b N = Choice.risk a b ↔ ∃ k : ℕ, k = (N : ℝ) * Choice.share a b) ∧
    (Choice.rounded a b N < regret n t d ↔ threshold n t d < N) := by
  have r := pair_losses h e z
  refine ⟨r.schedule_minimax N,r.rounded_le N,r.exact_iff N,?_⟩
  rw [← (losses_first h.pos h.positive z).1,threshold,div_lt_iff₀ r.posX]
  exact r.improves_iff N

theorem schedule_improves (N : ℕ) [NeZero N] :
    (∃ ε < regret n t d, ∃ s : Fin N → Mode, Scheduled n μ i W s ε) ↔ threshold n t d < N := by
  obtain ⟨l,_,_,f⟩ := schedule_game h e z N
  refine ⟨?_,fun b => ⟨_,f.mpr b,l.1⟩⟩
  rintro ⟨v,a,b⟩
  exact f.mp ((l.2 b).trans_lt a)

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
