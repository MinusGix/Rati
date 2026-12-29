import Rati.Bridge.ActivationPure
import Lean

/-!
# Exact worst-case returns for deterministic triggers

Read the tables from the robust lottery experiment itself. The
RobustCertificate checker separately verifies the references used for
regret. Each pure solution must attain the common bound on every panel
or do better, and must supply a covering tree at that bound.
-/

open Lean Rati.Bridge

namespace PureCertificate

abbrev Signal := Fin 16

structure Table where
  seen : Array (Array Nat)
  expand : Array Int
  buy : Array Int
  expand_cost : Array Nat
  buy_cost : Array Nat
  deriving FromJson, Inhabited

structure Reference where
  value : Nat
  deriving FromJson, Inhabited

structure Panel where
  table : Table
  purchase : Reference
  joint : Reference
  deriving FromJson, Inhabited

structure Suite where
  panels : Array Panel
  deriving FromJson

structure Proof where
  num : Int
  den : Nat
  actions : Array Nat
  tree : Json
  deriving FromJson

structure Menu where
  gain : Proof
  regret : Proof
  deriving FromJson

structure Result where
  purchase : Menu
  joint : Menu
  deriving FromJson

/-- A leaf names a workload. A split must have all three branches.
Every valid branch has depth at most the width of the signal. -/
def parseTree (n : Nat) (fuel : Nat) (v : Json) :
    Except String (ActivationPure.Tree Signal (Fin n)) := do
  if let .ok i := v.getNat? then
    if h : i < n then return .leaf ⟨i,h⟩
    throw "Invalid workload"
  let .succ left := fuel | throw "Too many splits"
  let [j, d, e, b] := (← v.getArr?).toList | throw "Expected three children"
  let s ← j.getNat?
  if h : s < 16 then
    return .split ⟨s,h⟩ (← parseTree n left d) (← parseTree n left e) (← parseTree n left b)
  throw "Invalid signal"

def incidence (ids : Array Nat) : Finset Signal :=
  Finset.univ.filter fun s => ids.contains s.val

def verify (panels : Array Panel) (result : Result) : IO Unit := do
  if panels.isEmpty then throw <| IO.userError "Empty game"
  for p in panels do
    let t := p.table
    let n := t.seen.size
    unless n > 0 && t.expand.size == 16 && t.buy.size == 16 &&
        t.expand_cost.size == n && t.buy_cost.size == n &&
        t.seen.all (fun xs => xs.all (· < 16)) do
      throw <| IO.userError "Malformed workload"
  let m := panels.size
  let rows := panels.flatMap (fun p => p.table.seen.map incidence)
  let n := rows.size
  let seen := fun b : Fin n => rows[b.val]!
  let owner := (Array.range m).flatMap fun i => Array.replicate panels[i]!.table.seen.size i
  let cost := fun (xs : Array Nat) (i : Fin m) (b : Fin n) =>
    if owner[b.val]! == i.val then (xs[b.val]! : ℚ) else 0
  let cE := cost (panels.flatMap (·.table.expand_cost))
  let cB := cost (panels.flatMap (·.table.buy_cost))
  let pB := fun (i : Fin m) (s : Signal) => (panels[i.val]!.table.buy[s.val]! : ℚ)
  for (joint, menu) in [(true, result.joint), (false, result.purchase)] do
    let pE := fun (i : Fin m) (s : Signal) =>
      if joint then (panels[i.val]!.table.expand[s.val]! : ℚ) else 0
    for (regret, r) in [(false, menu.gain), (true, menu.regret)] do
      unless r.den > 0 && r.actions.size == 16 &&
          r.actions.all (fun x => x == 0 || x == 2 || (joint && x == 1)) do
        throw <| IO.userError "Invalid policy or denominator"
      let E := Finset.univ.filter fun s : Signal => r.actions[s.val]! == 1
      let B := Finset.univ.filter fun s : Signal => r.actions[s.val]! == 2
      let z := (r.num : ℚ) / r.den
      let cap := fun i : Fin m =>
        let p := panels[i.val]!
        let ref := if regret then (if joint then p.joint else p.purchase).value else 0
        z * p.table.seen.size + ref
      let tree ← IO.ofExcept (parseTree m 16 r.tree)
      unless decide (Disjoint E B ∧ ∀ i : Fin m, cap i ≤
          ActivationAlternatives.value seen (pE i) (pB i) (cE i) (cB i) E B) do
        throw <| IO.userError "Pure policy falls short of its claimed guarantee"
      unless ActivationPure.check seen pE pB cE cB cap tree do
        throw <| IO.userError "Invalid upper bound on deterministic triggers"

end PureCertificate

open PureCertificate

def main (args : List String) : IO Unit := do
  let data :: proofs :: rest := args
    | throw <| IO.userError "Expected game data, certificates and optional further games"
  let mut games : Array Suite := #[]
  for path in data :: rest do
    let more : Array Suite ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
    games := games ++ more
  let results : Array Result ← IO.ofExcept (Json.parse (← IO.FS.readFile proofs) >>= fromJson?)
  unless !games.isEmpty && games.size == results.size do
    throw <| IO.userError "Missing deterministic results"
  for s in games, r in results do
    verify s.panels r
  IO.println s!"Verified {4*games.size} deterministic optima"
