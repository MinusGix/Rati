import Rati.Bridge.ActivationShift
import Lean

/-!
# Check a fitted set of request signals

Read exact integer allocations from the fitting log. Check their feasibility
and tightness by evaluating the decision procedure of `Activation.check_sound`.
Python separately reconstructs the input aggregates from proof receipts.
-/

open Lean Rati.Bridge.Activation

namespace ActivationCertificate

structure Panel where
  gross : Array Int
  seen : Array (Array Nat)
  cost : Array Nat
  deriving FromJson

structure Certificate where
  active : Array Nat
  allocation : Array (Array Nat)
  reward : Nat
  deriving FromJson

structure Candidate where
  table : Panel
  certificate : Certificate
  deriving FromJson

structure Fit where
  candidates : Array Candidate
  deriving FromJson

def checkCandidate (candidate : Candidate) (width : Nat) (report := true) : IO Unit := do
  let t := candidate.table
  let c := candidate.certificate
  let n := t.cost.size
  if n == 0 || t.seen.size != n || t.gross.size != width || c.allocation.size != n ||
      c.allocation.any (·.size != width) then throw <| IO.userError "Wrong certificate dimensions"
  for row in t.seen.push c.active do
    if row.any (· ≥ width) || row.toList.eraseDups.length != row.size then
      throw <| IO.userError "Invalid incidence relation"
  let select := fun ids : Array Nat => Finset.univ.filter fun s : Fin width => ids.contains s.val
  let seen := fun b : Fin n => select t.seen[b.val]!
  let p := fun s : Fin width => (t.gross[s.val]! : ℚ)
  let cost := fun b : Fin n => (t.cost[b.val]! : ℚ)
  let x := fun (b : Fin n) (s : Fin width) => ((c.allocation[b.val]!)[s.val]! : ℚ)
  let T := select c.active
  unless check seen p cost T x && decide (net seen p cost T = c.reward) do
    throw <| IO.userError s!"Certificate failed for {width} signals"
  if report then IO.println s!"Checked {n} blocks, {width} signals, optimum {c.reward}"

def verify (path : String) : IO Unit := do
  let fit : Fit ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  let widths := #[1, 4, 16, 64]
  unless fit.candidates.size == widths.size do throw <| IO.userError "Incomplete fit"
  for c in fit.candidates, w in widths do checkCandidate c w

structure Challenger where
  index : Nat
  active : Array Nat
  deriving FromJson

structure Shift where
  base : Panel
  byBlock : Array (Array Int)
  active : Array Nat
  num : Nat
  den : Nat
  challenger : Option Challenger
  checks : Array Certificate
  deriving FromJson

def value (t : Panel) (ids : Array Nat) : ℚ :=
  net (fun b : Fin t.cost.size =>
        Finset.univ.filter fun s : Fin t.gross.size => t.seen[b.val]!.contains s.val)
    (fun s => t.gross[s.val]!) (fun b => t.cost[b.val]!)
    (Finset.univ.filter fun s => ids.contains s.val)

/-- Reconstruct every single-block mixture after clearing the common
denominator n * den. A strict local gain at a tying endpoint witnesses
failure at every larger mixture fraction, by affinity. -/
def endpoints (path : String) : IO Unit := do
  let r : Shift ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  let t := r.base
  let n := t.cost.size
  let width := t.gross.size
  if n == 0 || width == 0 || r.den == 0 || r.num > r.den || r.byBlock.size != n ||
      t.seen.size != n || r.checks.size != n || r.byBlock.any (·.size != width) then
    throw <| IO.userError "Invalid shift panel"
  for j in [:width] do
    unless (r.byBlock.map (·[j]!)).sum == t.gross[j]! do
      throw <| IO.userError "Gross total disagrees with block ledger"
  let keep := r.den - r.num
  let add := n * r.num
  for i in [:n] do
    let shifted : Panel := {
      gross := (Array.range width).map fun j => keep * t.gross[j]! + add * (r.byBlock[i]!)[j]!
      seen := t.seen
      cost := (t.cost.map (keep * ·)).set! i ((keep + add) * t.cost[i]!)
    }
    let some cert := r.checks[i]? | throw <| IO.userError "Missing endpoint"
    if cert.active != r.active then throw <| IO.userError "Mismatched trigger"
    checkCandidate ⟨shifted, cert⟩ width false
    if let some c := r.challenger then
      if i == c.index then
        let here : Panel := ⟨r.byBlock[i]!, #[t.seen[i]!], #[t.cost[i]!]⟩
        if c.active.any (· ≥ width) || value shifted c.active != value shifted r.active ||
            value here c.active ≤ value here r.active then
          throw <| IO.userError "Challenger fails to cross"
  if r.num < r.den && !(r.challenger.any (·.index < n)) then
    throw <| IO.userError "Missing challenger"
  IO.println s!"Checked {n} endpoints, {width} signals, radius {r.num}/{r.den}"

end ActivationCertificate

def main : List String → IO Unit
  | [path] => ActivationCertificate.verify path
  | ["--endpoints", path] => ActivationCertificate.endpoints path
  | _ => throw <| IO.userError "Expected fit.json or --endpoints endpoints.json"
