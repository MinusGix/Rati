/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupEffective

/-!
# Adaptive program pairs tracking arbitrary moving targets

The question program chooses one finite rational portfolio from previous
replies. Its exact price at today's market is the new reply. The second
program gets the extended history and a coordinate and must publish that
coordinate of a safe market approaching the target. Both programs may be
partial outside runs on safe targets.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

/-- The target is allowed to change every day. -/
def MovingReplies (ask : Code) (P : Market ℕ ℚ) (y : ℕ → ℚ) : Prop :=
  ∀ i, ∃ o : Order, encode o ∈ ask.eval (encode (history y i)) ∧ y i = value (P i) (shares o)

/-- Successful reconstruction on exact observations of all safe moving targets. -/
def Recovers (W : WorldStream (ℕ → ℚ)) (ask publish : Code) : Prop :=
  ∀ P, IsLogicalInductorStream W eval Set.univ P →
    ∃ y Q, MovingReplies ask P y ∧ Quotes publish y Q ∧
      IsLogicalInductorStream W eval Set.univ Q ∧ Approaches W eval P Q

variable {ask publish : Code} {P Q : Market ℕ ℚ} {y : ℕ → ℚ} {W : WorldStream (ℕ → ℚ)}

/-- Simulate a partial question program with the earlier completion convention. -/
noncomputable def transcript (ask : Code) (P : Market ℕ ℚ) := (oracle ask).truthful P

theorem transcript_step (ask : Code) (P : Market ℕ ℚ) (i : ℕ) :
    transcript ask P i =
      value (P i) (shares (complete ask (encode (history (transcript ask P) i)))) :=
  Probe.truthful_eq (oracle ask) P i

theorem transcript_prefix {n : ℕ} (ask : Code) (same : ∀ i < n, P i = Q i) :
    history (transcript ask P) n = history (transcript ask Q) n := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    have prev := ih fun i hi => same i (Nat.lt_succ_of_lt hi)
    rw [Inspection.history_succ, Inspection.history_succ, transcript_step, transcript_step,
      prev, same n (Nat.lt_succ_self _)]

theorem MovingReplies.unique (ok : MovingReplies ask P y) : transcript ask P = y := by
  funext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    obtain ⟨o, asks, answer⟩ := ok i
    have prev : history (transcript ask P) i = history y i :=
      congrArg List.ofFn (funext fun j : Fin i => ih j.val j.isLt)
    rw [transcript_step, prev, complete_eq asks, answer]

/-- The completed programs agree with both real programs on every safe input. -/
theorem Recovers.run (ok : Recovers W ask publish)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    let y := transcript ask P
    let Q := read publish y
    MovingReplies ask P y ∧ Quotes publish y Q ∧
      IsLogicalInductorStream W eval Set.univ Q ∧ Approaches W eval P Q := by
  obtain ⟨y, Q, replies, quotes, good⟩ := ok P safe
  have same : read publish y = Q := funext fun i => funext fun j => complete_eq (quotes i j)
  simpa only [replies.unique, same] using And.intro replies (And.intro quotes good)

theorem Recovers.constants (ok : Recovers W ask publish) : SucceedsOn W ask publish :=
  fun p safe => ok (fun _ => p) safe

theorem Scan.recovers (ok : Scan W) : ∃ ask publish, Recovers W ask publish := by
  obtain ⟨_, ask, publish, _, _, _, impl, dec⟩ := ok
  refine ⟨ask, publish, fun P safe => ?_⟩
  let y := (Refresh.coordinates ℚ).truthful P
  refine ⟨y, _, ?_, impl.2 y, dec.2 P safe y ((Refresh.valid ℚ).accepts _)⟩
  intro i
  obtain ⟨o, asks, test⟩ := impl.1 y i
  refine ⟨o, asks, ?_⟩
  rw [test]
  exact Probe.truthful_eq _ _ _

end Rati.LogicalInduction.Universal.Groups.Program
