/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMessageCosts
import Rati.Condensation.ParityDialogueCosts
import Rati.Condensation.TwoReaderTranscript

/-!
# Seven two-message protocols on binary reports
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

/-- After a miss, full discloses the bit. The other six modes
all repeat the same mark and differ only on a first hit. -/
inductive Mode
  | full
  | stop
  | both
  | rare
  | heavy
  | bit
  | split
  deriving DecidableEq

/-- The other face of the same bit. -/
def other (i : Binary.Report) : Binary.Report := (i.1,!i.2)

/-- The opposite bit with the more frequent face. -/
def far (i : Binary.Report) := Binary.mate (other i)

def differs (i j : Binary.Report) := decide (j.1 ≠ i.1)

/-- The six partitions that can occur on a hit. The split reply
indicates which face was seen only in case of disagreement. -/
def probe (i : Binary.Report) (m : Mode) (j : Binary.Report) : Bool × Bool :=
  match m with
  | .full | .stop => (false,false)
  | .both => (Binary.event i j,false)
  | .rare => (Binary.event (Binary.mate i) j,false)
  | .heavy => (Binary.event (far i) j,false)
  | .bit => (differs i j,false)
  | .split => (differs i j,Binary.event (Binary.mate i) j)

def reply (i : Binary.Report) (m : Mode) (a : Bool) (j : Binary.Report) :=
  if a then probe i m j else (if m = .full then j.1 else Binary.event i j,false)

def record (i : Binary.Report) (m : Mode) := Dialogue.talk (Binary.event i) (reply i m)

variable {m : Mode}

theorem record_full (i : Binary.Report) (w z) :
    record i .full w = record i .full z ↔
      Local.flags (Binary.event i) Prod.fst w = Local.flags (Binary.event i) Prod.fst z := by
  cases a : Binary.event i w.1 <;> cases b : Binary.event i z.1 <;>
    simp [record,Dialogue.talk,Local.flags,Local.reply,a,b,reply,probe]

theorem on_miss (i : Binary.Report) (h : m ≠ .full) (w z) :
    reply i m false w = reply i m false z ↔ Binary.event i w = Binary.event i z := by
  simp [reply,h]

theorem record_talk (i : Binary.Report) (m : Mode) : Transcript 2 (record i m) :=
  Transcript.exchange (Binary.event i) (reply i m) (fun _ _ => Iff.rfl)

theorem reports (i j : Binary.Report) :
    j = i ∨ j = other i ∨ j = Binary.mate i ∨ j = far i := by
  revert i j
  decide

theorem other_prob (μ : Law Bool) (b : Bool) : μ.p (!b) = 1 - μ.p b := by
  have h : μ.p true + μ.p false = 1 := by simpa using μ.p.sum_eq_one
  cases b <;> simp only [Bool.not_false,Bool.not_true] <;> linarith only [h]

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
