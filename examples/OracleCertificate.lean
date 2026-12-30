import Rati.Bridge.InspectionOracle
import Rati.Bridge.ActivationInspection
import Lean

/-!
# Upper bounds for an arbitrarily informative inspection

Validate the setup and transfer allocations using the original request
ledger. At each positive break-even price require both an unsplit strategy
and a strategy paying for at least one split, with the same optimal return.
At zero it suffices to check optimality of an unsplit strategy.
-/

open Lean Rati.Bridge.InspectionOracle

namespace OracleCertificate

structure Request where
  block : Nat
  label : Nat
  gross : Int
  fee : Nat
  bit : Bool
  deriving Inhabited, FromJson

structure Proof where
  num : Nat
  den : Nat
  uniform : Bool
  active : Array Nat
  setup : Array Nat
  tax : Array Int
  witness : Option (Array Nat) := none
  deriving FromJson

structure Structural where
  num : Nat
  den : Nat
  uniform : Bool
  boundary : Bool
  active : Array Nat
  allocation : Array (Array Nat)
  witness : Option (Array Nat)
  deriving FromJson, Inhabited

structure Case where
  queries : Array Request
  cost : Array Nat
  free : Proof
  paid : Proof
  factor : Proof
  flat : Proof
  structural : Array Structural
  deriving FromJson

def index (n k : Nat) : IO (Fin n) :=
  if h : k < n then pure ⟨k, h⟩ else throw <| IO.userError "Unknown index"

def selection (n : Nat) (xs : Array Nat) : IO (Finset (Fin n)) := do
  let ids ← xs.mapM (index n)
  let T := ids.toList.toFinset
  unless T.card == xs.size do throw <| IO.userError "Repeated request"
  return T

/-- Reconstruct the 32-signal table directly from the per-request bill.
At a positive threshold require an unsplit maximizer and an alternative
with positive expense at the same value. -/
def verifyStructural (c : Case) : IO Unit := do
  let n := c.cost.size
  let index := fun s : Fin 16 × Bool => 2*s.1.val + s.2.toNat
  let mask := fun ids : Array Nat =>
    Finset.univ.filter fun s : Fin 16 × Bool => ids.contains (index s)
  -- The feasibility check accesses each block many times. Group its requests once.
  let blocks := (Array.range n).map fun b =>
    mask ((c.queries.filter (·.block == b)).map fun q => 2*q.label + q.bit.toNat)
  let seen := fun b : Fin n => blocks[b.val]!
  let valid := fun ids : Array Nat => ids.all (· < 32) && ids.toList.eraseDups.length == ids.size
  unless c.structural.size == 4 do throw <| IO.userError "Incomplete structural comparison"
  for p in c.structural, i in [:4] do
    unless p.den > 0 && p.boundary == decide (i ≥ 2) && p.uniform == (i == 3) &&
        (i != 0 || p.num == 0) && (i != 1 || p.num == p.den) &&
        p.allocation.size == n + 16 && p.allocation.all (·.size == 32) && valid p.active do
      throw <| IO.userError "Malformed structural allocation"
    let gain := fun s : Fin 16 × Bool => (p.den : ℚ) * c.queries.foldl (fun total r =>
      if r.label == s.1.val && r.bit == s.2 then total + (r.gross : ℚ) else total) (0 : ℚ)
    let fee := fun j : Fin 16 => (p.num : ℚ) * c.queries.foldl (fun total r =>
      if r.label != j.val then total else total + (if p.uniform then 1 else (r.fee : ℚ))) 0
    let cost := fun i : Fin n => (p.den : ℚ) * c.cost[i.val]!
    let row := fun b : Fin n ⊕ Fin 16 => Sum.elim Fin.val (fun j => n + j.val) b
    let x := fun (b : Fin n ⊕ Fin 16) (s : Fin 16 × Bool) =>
      ((p.allocation[row b]!)[index s]! : ℚ)
    let T := mask p.active
    unless Rati.Bridge.ActivationInspection.check seen gain cost fee T x do
      throw <| IO.userError "Suboptimal structural activation"
    if p.boundary && (Array.range 16).any (fun j =>
        p.active.contains (2*j) != p.active.contains (2*j+1)) then
      throw <| IO.userError "Threshold benchmark requires an inspection"
    match p.witness with
    | none =>
      if p.boundary && p.num > 0 then throw <| IO.userError "Missing structural witness"
    | some ids =>
      let W := mask ids
      unless p.boundary && valid ids &&
          Rati.Bridge.ActivationInspection.expense fee
            (Rati.Bridge.ActivationInspection.requests W) > 0 &&
          Rati.Bridge.ActivationInspection.value seen gain cost fee W ==
            Rati.Bridge.ActivationInspection.value seen gain cost fee T do
        throw <| IO.userError "Incorrect structural break-even witness"

def verify (c : Case) : IO Unit := do
  let n := c.queries.size
  unless n > 0 && c.queries.all (·.fee > 0) do throw <| IO.userError "Missing inspection fee"
  let first ← index c.cost.size 0
  let files ← c.queries.mapM (fun r => index c.cost.size r.block)
  let bins ← c.queries.mapM (fun r => index 16 r.label)
  let block := fun i : Fin n => files[i.val]?.getD first
  let label := fun i : Fin n => bins[i.val]!
  verifyStructural c
  unless !c.free.uniform && c.free.num == 0 && !c.paid.uniform && c.paid.num == c.paid.den &&
      !c.factor.uniform && c.flat.uniform && c.factor.active == c.flat.active do
    throw <| IO.userError "Invalid comparison"
  for (p, boundary) in [(c.free, false), (c.paid, false), (c.factor, true), (c.flat, true)] do
    unless p.den > 0 && p.setup.size == n && p.tax.size == n do
      throw <| IO.userError "Malformed allocation"
    let gross := fun i : Fin n => (c.queries[i.val]!.gross : ℚ) * p.den
    let cost := fun b : Fin c.cost.size => (c.cost[b.val] : ℚ) * p.den
    let fee := fun j : Fin 16 => (p.num : ℚ) * c.queries.foldl (fun total r =>
      if r.label != j.val then total else total + (if p.uniform then 1 else (r.fee : ℚ))) 0
    let a := fun i : Fin n => (p.setup[i.val]! : ℚ)
    let t := fun i : Fin n => (p.tax[i.val]! : ℚ)
    let T ← selection n p.active
    unless check block label gross cost fee T a t do
      throw <| IO.userError "Insufficient upper bound or invalid allocation"
    if boundary && (splits label T).card != 0 then
      throw <| IO.userError "The benchmark strategy paid for information"
    match p.witness with
    | none =>
      if boundary && p.num > 0 then throw <| IO.userError "Missing threshold witness"
    | some xs =>
      let W ← selection n xs
      unless boundary && expense label fee W > 0 &&
          value block label gross cost fee W == dual gross a t do
        throw <| IO.userError "Threshold not sharp"

end OracleCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected oracle-cases.json"
  let cases : Array OracleCertificate.Case ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  if cases.isEmpty then throw <| IO.userError "No inspection panels"
  for c in cases do OracleCertificate.verify c
  IO.println s!"Verified structural and ideal prices for {cases.size} panels"
