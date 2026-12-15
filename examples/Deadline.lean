import Rati.Bridge.TimingMemory
import Rati.Bridge.ProbeValue

/-! Check with `lake build examples/Deadline.lean`. Print the comparisons
with `lake env lean examples/Deadline.lean`. -/

open Rati.Bridge.ProgramChoice Rati.Bridge.ProgramChoice.Deadline

namespace DeadlineExamples

def trial : Setup := { latency := some 4 }
def fast : Setup := { simRate := 1 }
def slow : Setup := { simRate := 1, delay := fun _ => 5 }
def proofs : Setup := { proofRate := 1 }
def mixed : Setup := { simRate := 1, delay := fun | .fair => 0 | .kind => 5 }

-- Search the actual readouts using the decision checker. A miss means
-- that no deterministic selector works across all contexts in the test.
def first {M : Type} [DecidableEq M] (s : Setup) (store : Opponent → M) :=
  (List.range 10).find? fun t => (task (s.readout t)).failures store == ∅

#guard first {} (remember .C) = none
#guard first {} (remember .D) = some 0
#guard first trial blind = some 4
#guard first fast blind = some 2
#guard first slow blind = some 7
#guard first proofs blind = some 3
#guard first { slow with proofRate := 1 } blind = some 3
#guard first { slow with simRate := 4, proofRate := 1 } blind = some 2

#eval [("previous D reply", first {} (remember .D)), ("new trial", first trial blind),
  ("fast simulation", first fast blind), ("slow simulation", first slow blind),
  ("proof search", first proofs blind)]

-- A known time difference makes a timeout useful. The selector defects
-- against the slow cooperator before the simulated answer has returned.
#guard simulate 2 5 .kind false = none
#guard mixed.earned blind 1 .kind = 3/4
#guard mixed.earned blind 2 .kind = 1
#guard mixed.earned blind 2 .fair = 3/4
#guard proveReply 2 .kind = false
#guard proveReply 3 .kind = true
#guard proveReply 3 .fair = false

-- Both delay assignments are possible. Try logging only the assignment.
def firstUnknown {M : Type} [DecidableEq M] (s : Setup) (log : Bool → M) :=
  (List.range 10).find? fun t => (s.uncertain t).failures (log ∘ Prod.fst) == ∅

def forget (_ : Bool) := ()

#guard firstUnknown mixed forget = some 7
#guard firstUnknown mixed id = some 2
#guard firstUnknown { mixed with proofRate := 1 } forget = some 3
#guard firstUnknown { mixed with proofRate := 1 } id = some 2
#eval [("without calibration", firstUnknown mixed forget),
  ("with calibration", firstUnknown mixed id),
  ("without calibration, with proofs", firstUnknown { mixed with proofRate := 1 } forget)]

-- At q = 1/3 a fresh trial arriving at tick 2 is valuable for one tick
-- before the proof search catches up. The best fallback depends on q.
#guard best (1/4) blind () = .D
#guard best (1/2) blind () = .C
#guard proofs.gain blind (1/3) 2 1 = 0
#guard proofs.gain blind (1/3) 2 2 = 1/6
#guard proofs.gain blind (1/3) 2 3 = 0
#guard proofs.gain (remember .D) (1/3) 2 2 = 0
#eval (List.range 5).map fun t => (t, proofs.gain blind (1/3) 2 t)

end DeadlineExamples
