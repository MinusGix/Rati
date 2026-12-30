/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import Rati.Bridge.LemmaReuse

/-!
# Reprice the join proof directly from the raw logs

Check the winning hint subset and evaluate the purchase ledger for every
nonempty prefix of the two matched routes using the simplified state.
The ledger measures raw heartbeats. No common unit price per proof is
required since all paired attempts on these twenty goals succeeded.
-/

namespace JoinReceipts

open Lean Rati.Bridge.LemmaReuse

structure Bill where
  status : String
  heartbeats : Nat
  used : Bool
  deriving FromJson

structure Row where
  line : Nat
  phase : String
  «repeat» : Nat
  mask : Option Nat := none
  bill : Bill
  deriving FromJson

/-- Round an even-sample median to the nearest integer, with ties to even. -/
def read (rows : Array Row) (ok used : Bool) : IO Attempt := do
  let expected := if ok then "accepted" else "failure"
  unless (rows.map Row.repeat).toList.mergeSort == List.range 8 &&
      rows.all (fun r => r.bill.status == expected && r.bill.used == used) do
    throw <| IO.userError "Mismatched join receipts"
  let costs := (rows.map (·.bill.heartbeats)).toList.mergeSort.toArray
  let sum := costs[3]! + costs[4]!
  return ⟨ok, sum / 2 + if sum % 4 == 3 then 1 else 0⟩

def ledger (rows : Array Pair) : Ledger :=
  batch fun i : Fin rows.size => rows[i]

def report (path : String) : IO Json := do
  let data : Array Row ← (← IO.FS.lines path).mapM fun line =>
    IO.ofExcept (Json.parse line >>= fromJson?)
  let setup := (← read (data.filter (·.phase == "setup")) true false).work
  let mut extra := 0
  for mask in [:8] do
    let r ← read (data.filter (fun t => t.phase == "subset" && t.mask == some mask))
      (mask == 7) false
    if mask != 7 then extra := extra + r.work
  let later := data.filter (·.phase == "later")
  let lines := (later.map Row.line).toList.eraseDups.mergeSort
  unless lines.length == 20 do throw <| IO.userError "Expected twenty future statements"
  let mut pairs := #[]
  let mut nominated : Array Int := #[]
  let mut searched : Array Int := #[]
  for line in lines do
    let arm (mask : Nat) := later.filter fun t => t.line == line && t.mask == some mask
    let a ← read (arm 4) true false
    let b ← read (arm 5) true true
    pairs := pairs.push (⟨a, b, 1⟩ : Pair)
    let account := ledger pairs
    nominated := nominated.push (account.net 0 0 setup).num
    searched := searched.push (account.net 0 0 (setup + extra : Nat)).num
  return Json.mkObj [("nominated", toJson nominated), ("searched", toJson searched),
    ("uses", toJson (ledger pairs).uses), ("setup", toJson setup), ("extra", toJson extra)]

end JoinReceipts

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw <| IO.userError "Supply followup/trials.jsonl"
  for path in paths do IO.println (← JoinReceipts.report path).compress
