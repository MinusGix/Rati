/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPenalty
import Rati.Learning.TaggedGains
import Rati.Learning.DisclosureGains

/-!
# The same hit comparison with a specified prior
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning Parallel

/-- On the row of the marked bit, let a be the prior mass of
agreement and b that of disagreement. -/
def adjustment (q a b : ℝ) (m : Mode) :=
  Channel.alignment (silencePair q m) (fun x => if x then b else a)

def priorCost (q a b : ℝ) (m k : Mode) :=
  adjustment q a b m * penalty q m k

variable {μ : Law Bool} {i : Binary.Report} {m k : Mode} (prior : ProbDist (Bool × Bool) ℝ)

theorem hit_weight (μ : Law Bool) (i : Binary.Report) (y : Bool) :
    Channel.branchWeight (experiment μ (Binary.event i)) true prior.prob y =
      μ.p i.2 * prior (i.1,y) := by
  simp [Channel.branchWeight,mark_probability,ite_mul]

theorem hit_adjustment (μ : Law Bool) (i : Binary.Report) (m : Mode) :
    Channel.alignment (silence (μ.p i.2) i m)
      (Channel.branchWeight (experiment μ (Binary.event i)) true prior.prob) =
      μ.p i.2 * adjustment (μ.p i.2) (prior (i.1,i.1)) (prior (i.1,!i.1)) m := by
  simp only [adjustment,Channel.alignment,Channel.guessScale,hit_weight,at_bit,
    ← mul_assoc,mul_min_of_nonneg _ _ (μ.pos _).le,← mul_div_assoc]
  cases i.1 <;> simp [add_comm,min_comm]

/-- Only the two state masses on the marked row are relevant.
This is exact for every prior, including singular priors. -/
theorem prior_cost (h : m ≠ .full) (r : k ≠ .full) :
    IsGreatest ((Dialogue.signal μ μ (record i m)).gains
      (Dialogue.signal μ μ (record i k)) prior.prob)
      (priorCost (μ.p i.2) (prior (i.1,i.1)) (prior (i.1,!i.1)) m k) := by
  rw [record,record,Dialogue.signal_talk,Dialogue.signal_talk,
    Channel.tagged_gains _ _ _ true (same_miss μ i h r) prior.nonneg]
  change IsGreatest ((experiment μ (probe i m)).gains (experiment μ (probe i k)) _) _
  rw [Channel.gains_congr _ (probe_erased μ i m) (erased_probe μ i m)
    (probe_erased μ i k) (erased_probe μ i k),priorCost,← penalty_eq (i := i) h r,change_reply h r,
    Channel.deficiency_congr (probe_erased μ i m) (erased_probe μ i m)
      (probe_erased μ i k) (erased_probe μ i k),
    ← mul_assoc,mul_comm (adjustment _ _ _ _),← hit_adjustment prior μ i m]
  exact Channel.disclosure_gains_eq _ (silence_mem μ i m) _ fun y => by
    rw [hit_weight]
    exact mul_nonneg (μ.pos _).le (prior.nonneg _)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
