/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import Rati.LogicalInduction.SearchDeadline

/-!
# Replay A2's recorded deadlines with B1's payoff function

Run with `lake env lean --run examples/ProofReceipts.lean a2_test.jsonl analysis.json`.
The Python evaluator validates the sample and rotation. This independent replay
recomputes coverage at each reported budget from the raw receipt costs, using
`SearchDeadline.Receipt.median` and `SearchDeadline.paid`. It assumes the measured
status and cost in each row, with no access to the source theorem.
-/

namespace ProofReceipts

open Lean Rati.LogicalInduction.SearchDeadline

structure Row where
  family : String
  line : Nat
  method : String
  «repeat» : Nat
  status : String
  heartbeats : Nat
  wall_ns : Nat
  deriving FromJson

abbrev Goal := String × Nat
abbrev Key := Goal × String
abbrev Runs := Std.HashMap Key (List Row)

def methods := ["rfl", "simp", "grind", "rfl_grind", "rfl_simp_grind"]

def readRuns (path : String) : IO Runs := do
  let mut runs : Runs := {}
  for line in (← IO.FS.lines path) do
    let row : Row ← IO.ofExcept (Json.parse line >>= fromJson?)
    unless row.«repeat» < 3 && methods.contains row.method &&
        ["accepted", "failure", "capped"].contains row.status do
      throw <| IO.userError s!"Unexpected row at {row.family} line {row.line}"
    let key := ((row.family, row.line), row.method)
    let prev := runs.getD key []
    if prev.any fun r => r.«repeat» == row.«repeat» then
      throw <| IO.userError s!"Duplicate repetition at {key}"
    runs := runs.insert key (row :: prev)
  if runs.isEmpty then throw <| IO.userError "No observations"
  return runs

/-- Configured heartbeats and milliseconds, in the raw units stored by Lean. -/
def clock (metric : String) : IO ((Row → Nat) × Nat) := do
  match metric with
  | "heartbeats" => return (Row.heartbeats, 1000)
  | "wall_ns" => return (Row.wall_ns, 1000000)
  | _ => throw <| IO.userError s!"Unknown clock {metric}"

def finish (work : Row → Nat) (r : Row) : Option Nat :=
  if r.status == "accepted" then some (work r) else none

def replay (runs : Runs) (summary : Json) : IO Unit := do
  let metric ← IO.ofExcept (summary.getObjValAs? String "metric")
  let (work, scale) ← clock metric
  let deadline ← IO.ofExcept (summary.getObjValAs? Nat "deadline")
  let unit ← IO.ofExcept (summary.getObjValAs? Nat "unit")
  unless unit == scale do throw <| IO.userError s!"Wrong unit for {metric}"
  let total ← IO.ofExcept (summary.getObjValAs? Nat "total")
  let counts ← IO.ofExcept (summary.getObjVal? "coverage")
  let oracle ← IO.ofExcept (summary.getObjValAs? Nat "oracle")
  let goals := (runs.toList.map fun pair => pair.1.1).eraseDups
  unless goals.length == total do throw <| IO.userError "Incorrect goal count"
  let mut solved : Std.HashSet Goal := {}
  for method in methods do
    let mut hits := 0
    for g in goals do
      let [a,b,c] := runs.getD (g, method) []
        | throw <| IO.userError s!"Missing repetitions for {method} on {g}"
      let t := Receipt.median (finish work a) (finish work b) (finish work c)
      if paid (fun (_ : Unit) (_ : Key) => t) () ((g, method), deadline * unit) = 1 then
        hits := hits + 1
        solved := solved.insert g
    let expected ← IO.ofExcept (counts.getObjValAs? Nat method)
    unless hits == expected do
      throw <| IO.userError s!"{method} at {deadline} {metric} gave {hits}, expected {expected}"
  unless solved.size == oracle do throw <| IO.userError s!"Oracle mismatch for {metric} {deadline}"

end ProofReceipts

def main (args : List String) : IO Unit := do
  let [attempts, analysis] := args
    | throw <| IO.userError "Supply an attempt JSONL and the matching analysis JSON"
  let runs ← ProofReceipts.readRuns attempts
  let raw ← IO.FS.readFile analysis
  let rows ← IO.ofExcept (Lean.Json.parse raw >>= Lean.Json.getArr?)
  if rows.isEmpty then throw <| IO.userError "No analysis rows"
  for row in rows do ProofReceipts.replay runs row
  IO.println s!"Checked {runs.size} triples at {rows.size} deadlines"
