/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import Rati.Bridge.Stopping

/-!
# Apply the finite stopping theorem and the purchase ledger to measured receipts

Run `lake env lean --run examples/DecisionReceipts.lean` with the single-command
test, the stress trials and the binomial trials (all JSONL). The Python checks
control the sample, source, kernel replay, expected actions and timing. This
independent pass takes those receipts as input and uses raw heartbeat units.
The savings at each information level use hindsight and free decisions.
-/

namespace DecisionReceipts

open Lean Rati.Bridge.LemmaReuse Rati.Bridge.Stopping

structure Trial where
  heartbeats : Nat
  «repeat» : Nat
  status : String
  deriving FromJson

/-- Exactly three concordant observations per action. -/
def median (trials : List Trial) : IO Attempt := do
  let [a, b, c] := trials
    | throw <| IO.userError "Expected three measurements"
  unless [a.«repeat», b.«repeat», c.«repeat»].mergeSort == [0,1,2] &&
      a.status == b.status && b.status == c.status &&
      ["accepted", "empty", "failure"].contains a.status do
    throw <| IO.userError "Missing, unstable or censored measurement"
  let x := a.heartbeats
  let y := b.heartbeats
  let z := c.heartbeats
  return ⟨a.status == "accepted", max (min x y) (min z (max x y))⟩

structure Statement where
  key : String
  search : Search
  allowed : Bool
  count : Nat
  vector : String
  actual : Attempt

structure A3 extends Trial where
  family : String
  line : Nat
  method : String
  allowed : Bool
  features : Json
  deriving FromJson

def readStops (path : String) (size : Nat) : IO (Array Statement) := do
  let mut groups : Std.HashMap String (List A3) := {}
  for raw in (← IO.FS.lines path) do
    let t : A3 ← IO.ofExcept (Json.parse raw >>= fromJson?)
    if t.line < 6 then continue -- controls, already checked by the driver
    let key := s!"{t.family}:{t.line}"
    groups := groups.insert key (t :: groups.getD key [])
  unless groups.size == size do throw <| IO.userError "Unexpected sample size"
  let mut result := #[]
  for (key, ts) in groups do
    let action (m : String) := ts.filter (·.method == m)
    let read (m : String) := median ((action m).map A3.toTrial)
    let t :: _ := action "single" | throw <| IO.userError "No gate decision"
    let n ← IO.ofExcept (t.features.getObjValAs? Nat "binders")
    unless ts.length == 9 && (action "single").all (fun r =>
        r.allowed == decide (n ≤ 1) && r.features == t.features) do
      throw <| IO.userError s!"Inconsistent rule on {key}"
    let search : Search := ⟨← read "fused", ← read "prefix"⟩
    let actual ← read "single"
    unless actual.accepted == (search.play t.allowed).assisted.accepted do
      throw <| IO.userError s!"Contradictory proof outcome on {key}"
    result := result.push ⟨key, search, t.allowed, n, t.features.compress, actual⟩
  return result

def bound {M : Type} [DecidableEq M] (rows : Array Statement) (key : Statement → M) : Json :=
  let test := fun g : Fin rows.size => rows[g].search
  let record := fun g : Fin rows.size => key rows[g]
  let gross := saved test record (best test record)
  Json.mkObj [("records", toJson (Finset.univ.image record).card), ("saved", toJson gross.num)]

def report (name : String) (rows : Array Statement) : IO Unit := do
  let full := rows.filter (·.search.full.accepted)
  let lost := (full.filter (!·.actual.accepted)).map (·.key)
  let gain := rows.foldl (fun total r =>
    total + (r.search.full.work : Int) - r.actual.work) (0 : Int)
  IO.println (Json.mkObj [
    ("sample", toJson name), ("goals", toJson rows.size), ("full", toJson full.size),
    ("lost", toJson (lost.toList.mergeSort)), ("actual_saved", toJson gain),
    ("gate", bound rows Statement.allowed), ("count", bound rows Statement.count),
    ("features", bound rows Statement.vector), ("identity", bound rows Statement.key)]).compress

structure C1 extends Trial where
  phase : String
  arm : String
  «block» : Option String
  index : Option Nat
  deriving FromJson

def readBills (path : String) : IO Unit := do
  let rows ← (← IO.FS.lines path).mapM fun raw =>
    IO.ofExcept (Json.parse raw >>= fromJson? (α := C1))
  unless rows.size == 396 do throw <| IO.userError "Unexpected C1 trial count"
  let get (arm : String) (b : Option String) (i : Option Nat) := do
    let trials := rows.toList.filter fun r =>
      r.arm == arm && r.block == b && r.index == i &&
        r.phase == (if b.isSome then "goal" else "setup")
    median (trials.map C1.toTrial)
  for b in ["dense4", "dense5", "sparse", "unused"] do
    for arm in ["four", "five", "lazy"] do
      let setup ← get arm none none
      let mut pairs : Array Pair := #[]
      let mut path : Array Int := #[]
      for i in [:8] do
        let a ← get "direct" b i
        let t ← get arm b i
        unless a.accepted && t.accepted do throw <| IO.userError "Unequal coverage"
        pairs := pairs.push ⟨a, t, 1⟩
        let ledger := batch fun g : Fin pairs.size => pairs[g]
        path := path.push (ledger.net 0 0 setup.work).num
      IO.println (Json.mkObj [("block", toJson b), ("arm", toJson arm),
        ("prefix", toJson path)]).compress

end DecisionReceipts

open DecisionReceipts in
def main (args : List String) : IO Unit := do
  let [held, challenge, purchases] := args
    | throw <| IO.userError "Supply single_test.jsonl, challenge trials.jsonl and c1.jsonl"
  let a ← readStops held 150
  let b ← readStops challenge 45
  if a.any fun x => b.any fun y => x.key == y.key then throw <| IO.userError "Overlap"
  report "test" a
  report "challenge" b
  report "combined" (a ++ b)
  readBills purchases
