/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesSilence
import Rati.Learning.TaggedDeficiency
import Rati.Learning.DisclosureGap

/-!
# Exact worst loss from changing the optimal hit answer
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning Parallel

/-- The first coordinate is agreement, the second disagreement.
Only the bit matters for the rates. -/
def silencePair (q : ℝ) (m : Mode) := silence q (false, false) m

/-- Worst loss of normalized decision value from committing to m
when k was also available. The order of the arguments matters. -/
def penalty (q : ℝ) (m k : Mode) : ℝ :=
  let s := silencePair q m
  let t := silencePair q k
  q * max 0 ((s false * s true - min (s true * t false) (s false * t true)) /
    (s false + s true))

variable {μ : Law Bool} {i : Binary.Report} {m k : Mode}

theorem mark_probability (μ : Law Bool) (i : Binary.Report) (x : Bool) :
    experiment μ (Binary.event i) x true = if x = i.1 then μ.p i.2 else 0 := by
  rw [experiment_apply,two_faces μ _ i.2]
  simp [Binary.event,Prod.ext_iff]

theorem same_miss (μ : Law Bool) (i : Binary.Report) (a : m ≠ .full) (b : k ≠ .full) :
    ∀ j, j ≠ true → experiment μ (reply i m j) = experiment μ (reply i k j) := by
  intro j ne
  congr 1
  funext u
  simp [reply,ne,a,b]

theorem change_reply (a : m ≠ .full) (b : k ≠ .full) :
    (Dialogue.signal μ μ (record i m)).deficiency (Dialogue.signal μ μ (record i k)) =
      μ.p i.2 * (experiment μ (probe i m)).deficiency (experiment μ (probe i k)) := by
  have f : ∀ y, experiment μ (Binary.event i) y true ≤ experiment μ (Binary.event i) i.1 true :=
    fun y => by
      rw [mark_probability,mark_probability,ite_eq_left rfl]
      split <;> first | exact le_rfl | exact (μ.pos _).le
  rw [record,record,Dialogue.signal_talk,Dialogue.signal_talk,
    Channel.tagged_deficiency _ _ _ true i.1 (same_miss μ i a b) f,mark_probability,ite_eq_left rfl]
  rfl

theorem at_bit (q : ℝ) (i : Binary.Report) (m : Mode) (x : Bool) :
    silence q i m x = silencePair q m (x ^^ i.1) := by
  cases m <;> simp [silencePair,silence]

/-- Every prior on the two bits and every future finite decision
problem is covered. The worst case is attained. -/
theorem penalty_eq (a : m ≠ .full) (b : k ≠ .full) :
    (Dialogue.signal μ μ (record i m)).deficiency (Dialogue.signal μ μ (record i k)) =
      penalty (μ.p i.2) m k := by
  rw [change_reply a b,Channel.deficiency_congr (probe_erased μ i m) (erased_probe μ i m)
    (probe_erased μ i k) (erased_probe μ i k),erased,erased,Channel.disclosure_deficiency]
  simp only [penalty,at_bit]
  cases i.1 <;> simp [mul_comm,add_comm,min_comm]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
