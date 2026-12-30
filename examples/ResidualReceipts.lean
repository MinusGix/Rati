/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean.Data.Json
import Rati.Bridge.StoppingInformation

/-!
# Replay the value of inspecting residual goals

Run `lake env lean --run examples/ResidualReceipts.lean batch.json ...`.
Each file supplies a JSON array of prefix misses, one row per goal. Trust
the recorded rescue flags, integer features and median raw heartbeat bills.
Check the refinement and recompute all four hindsight values. Output one
JSON object per file. The common cost of observing the cheap label is
already sunk. Only inspection adds a bill here.

Group by fine key once, then compress each cheap group to two synthetic
records before running the stopping rule. This avoids a scan of the entire
sample for each decision. The hash tables are ordinary executable code.
-/

namespace ResidualReceipts

open Lean Rati.Bridge.Stopping Rati.Bridge.Stopping.Information

abbrev Key := Array Int

structure Row where
  cheap : Key
  fine : Key
  rescue : Bool
  short : Nat
  full : Nat
  bill : Nat
  deriving FromJson

structure Totals where
  rescues : Nat := 0
  short : Nat := 0
  full : Nat := 0
  bill : Nat := 0

def Row.totals (r : Row) : Totals :=
  ⟨r.rescue.toNat, r.short, r.full, r.bill⟩

def Totals.merge (a b : Totals) : Totals :=
  ⟨a.rescues + b.rescues, a.short + b.short, a.full + b.full, a.bill + b.bill⟩

/-- Every prefix missed. A record must continue if any full attempt rescued a proof. -/
def Totals.search (a : Totals) : Search :=
  ⟨⟨decide (0 < a.rescues), a.full⟩, ⟨false, a.short⟩⟩

theorem merge_delta (a b : Totals) :
    (a.merge b).search.delta = a.search.delta + b.search.delta := by
  simp [Search.delta, Totals.search, Totals.merge]
  ring

theorem merge_rescue (a b : Totals) :
    (a.merge b).search.rescue = (a.search.rescue || b.search.rescue) := by
  simp [Search.rescue, Totals.search, Totals.merge]

/-- Once a whole fine key has been aggregated, its `room` is the safe
saving at that key. Merging keys with the same optimal action preserves
their total saving even when some individual deltas are negative. -/
theorem merge_room (a b : Totals) (same : a.search.room = 0 ↔ b.search.room = 0) :
    (a.merge b).search.room = a.search.room + b.search.room := by
  have zero (x : Search) : x.room = 0 ↔ x.rescue ∨ x.delta ≤ 0 := by
    cases h : x.rescue <;> simp [Search.room, h]
  by_cases h : a.search.room = 0
  · rw [h, same.mp h, zero_add, zero, merge_rescue, Bool.or_eq_true, merge_delta]
    rcases (zero _).mp h with ha | ha
    · exact Or.inl (Or.inl ha)
    rcases (zero _).mp (same.mp h) with hb | hb
    · exact Or.inl (Or.inr hb)
    · exact Or.inr (add_nonpos ha hb)
  · have off (x : Search) (hx : x.room ≠ 0) : x.rescue = false ∧ 0 < x.delta := by
      simpa [zero, not_or] using hx
    obtain ⟨ra, da⟩ := off a.search h
    obtain ⟨rb, db⟩ := off b.search (mt same.mpr h)
    simp [Search.room, merge_delta, merge_rescue, ra, rb, da.le, db.le, add_nonneg da.le db.le]

structure Cell where
  stop : Totals := {}
  keep : Totals := {}

def Cell.add (c : Cell) (a : Totals) : Cell :=
  if a.search.room = 0 then { c with keep := c.keep.merge a }
  else { c with stop := c.stop.merge a }

/-- Equal fine records must imply equal cheap labels even if the feature
arrays vary in length. A prefix check alone would miss this case. -/
def collect (rows : Array Row) : Except String (Std.HashMap Key Cell) := do
  let mut records : Std.HashMap Key (Key × Totals) := {}
  for r in rows do
    unless r.cheap.isPrefixOf r.fine do throw "Cheap label is not a prefix of the fine record"
    let (label, prev) := records.getD r.fine (r.cheap, {})
    unless label == r.cheap do throw "Fine record has two different cheap labels"
    records := records.insert r.fine (label, prev.merge r.totals)
  let mut cells : Std.HashMap Key Cell := {}
  for (_, label, total) in records do
    cells := cells.insert label ((cells.getD label {}).add total)
  return cells

structure Report where
  goals : Nat
  rescues : Nat := 0
  coarse : Int := 0
  free : Int := 0
  always : Int := 0
  selective : Int := 0
  groups : Nat
  inspected : Nat := 0
  deriving ToJson

def report (rows : Array Row) : Except String Report := do
  let cells ← collect rows
  let mut out : Report := { goals := rows.size, groups := cells.size }
  for (_, cell) in cells do
    let test (b : Bool) := if b then cell.keep.search else cell.stop.search
    let label (_ : Bool) := ()
    let bill (_ : Unit) : ℚ := (cell.keep.bill + cell.stop.bill : Nat)
    let p := select test id label bill
    let coarse := coarseValue test id label ()
    let free := fineValue test id label ()
    let always := free - bill ()
    let selective := cellNet test id label bill p ()
    unless [coarse, free, always, selective].all (·.den == 1) do
      throw "Expected integral heartbeat totals"
    out := {
      out with
      rescues := out.rescues + cell.keep.rescues + cell.stop.rescues
      coarse := out.coarse + coarse.num
      free := out.free + free.num
      always := out.always + always.num
      selective := out.selective + selective.num
      inspected := out.inspected + (p.inspect ()).toNat }
  return out

end ResidualReceipts

open Lean ResidualReceipts in
def main (args : List String) : IO Unit := do
  if args.isEmpty then throw <| IO.userError "Supply a JSON array file per batch"
  for path in args do
    let input ← IO.FS.readFile path
    let result ← IO.ofExcept (Json.parse input >>= fromJson? >>= report)
    IO.println (toJson result).compress
