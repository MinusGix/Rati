import Rati.Bridge.ActivationRobust
import Lean

/-!
# Check a policy lottery against all fixed choices of signals

Inputs use raw heartbeats. Rebuild the merged table and per-file payoffs
in Lean. Check each panel optimum to justify the reference for regret.
The proposed lottery only lists its own pure strategies.
-/

open Lean Rati.Bridge

namespace RobustCertificate

abbrev Signal := Fin 16
abbrev Allocation := Array (Array (Array Nat))

structure Table where
  seen : Array (Array Nat)
  expand : Array Int
  buy : Array Int
  expand_cost : Array Nat
  buy_cost : Array Nat
  deriving FromJson, Inhabited

structure Plan where
  actions : Array Nat
  proof : Allocation
  value : Nat
  deriving FromJson, Inhabited

structure Panel where
  table : Table
  purchase : Plan
  joint : Plan
  deriving FromJson, Inhabited

structure Game where
  num : Int
  den : Nat
  weights : Array Nat
  scale : Nat
  actions : Array (Array Nat)
  mass : Array Nat
  allocation : Allocation
  deriving FromJson

structure Study where
  pooled : Plan
  gain : Game
  regret : Game
  deriving FromJson

structure Suite where
  panels : Array Panel
  purchase : Study
  joint : Study
  deriving FromJson

def valid (joint : Bool) (a : Array Nat) :=
  a.size == 16 && a.all (fun k => k == 0 || k == 2 || (joint && k == 1))

def shape (n : Nat) (x : Allocation) :=
  x.size == 2 && x.all fun m => m.size == n && m.all (·.size == 16)

def select (k : Nat) (actions : Array Nat) : Finset Signal :=
  Finset.univ.filter fun s => actions[s.val]! == k

def incidence (ids : Array Nat) : Finset Signal :=
  Finset.univ.filter fun s => ids.contains s.val

def verifyPlan (t : Table) (plan : Plan) (joint : Bool) : IO Unit := do
  let n := t.seen.size
  unless n > 0 && t.expand.size == 16 && t.buy.size == 16 &&
      t.expand_cost.size == n && t.buy_cost.size == n &&
      valid joint plan.actions && shape n plan.proof do
    throw <| IO.userError "Invalid table dimensions or action"
  for ids in t.seen do
    if ids.isEmpty || ids.any (· ≥ 16) || ids.toList.eraseDups.length != ids.size then
      throw <| IO.userError "Invalid incidence list"
  let rows := t.seen.map incidence
  let seen := fun b : Fin n => rows[b.val]!
  let pE := fun s : Signal => if joint then (t.expand[s.val]! : ℚ) else 0
  let pB := fun s : Signal => (t.buy[s.val]! : ℚ)
  let cE := fun b : Fin n => (t.expand_cost[b.val]! : ℚ)
  let cB := fun b : Fin n => (t.buy_cost[b.val]! : ℚ)
  let x := fun (k : Nat) (b : Fin n) (s : Signal) =>
    (((plan.proof[k]!)[b.val]!)[s.val]! : ℚ)
  let E := select 1 plan.actions
  let T := select 2 plan.actions
  unless ActivationAlternatives.check seen pE pB cE cB E T (x 0) (x 1) &&
      ActivationAlternatives.value seen pE pB cE cB E T == (plan.value : ℚ) do
    throw <| IO.userError "Bad panel or pooled optimum"

def total (panels : Array Panel) : Table :=
  let sum := fun f : Table → Array Int =>
    (Array.range 16).map fun i => panels.foldl (fun z p => z + (f p.table)[i]!) 0
  ⟨panels.flatMap (·.table.seen), sum Table.expand, sum Table.buy,
    panels.flatMap (·.table.expand_cost), panels.flatMap (·.table.buy_cost)⟩

def verify (panels : Array Panel) (study : Study) (joint : Bool) : IO Unit := do
  for p in panels do
    verifyPlan p.table (if joint then p.joint else p.purchase) joint
  let combined := total panels
  verifyPlan combined study.pooled joint
  let m := panels.size
  let n := combined.seen.size
  let rows := combined.seen.map incidence
  let seen := fun b : Fin n => rows[b.val]!
  -- Extend each table to all blocks, with zero cost outside its own panel.
  let owner := (Array.range m).flatMap fun i => Array.replicate panels[i]!.table.seen.size i
  let size := fun i : Fin m => (panels[i.val]!.table.seen.size : ℚ)
  let cost := fun (xs : Array Nat) (i : Fin m) (b : Fin n) =>
    if owner[b.val]! == i.val then (xs[b.val]! : ℚ) / size i else 0
  let pE := fun (i : Fin m) (s : Signal) =>
    if joint then (panels[i.val]!.table.expand[s.val]! : ℚ) / size i else 0
  let pB := fun (i : Fin m) (s : Signal) => (panels[i.val]!.table.buy[s.val]! : ℚ) / size i
  for (g, regret) in [(study.gain, false), (study.regret, true)] do
    let l := g.mass.size
    let q := g.mass.sum
    let d := g.weights.sum
    unless q > 0 && d > 0 && g.den > 0 && g.scale > 0 && g.weights.size == m &&
        g.actions.size == l && g.actions.all (valid joint) && shape n g.allocation do
      throw <| IO.userError "Bad lottery dimensions or denominator"
    let π := fun a : Fin l => (g.mass[a.val]! : ℚ) / q
    let w := fun i : Fin m => (g.weights[i.val]! : ℚ) / d
    let r := fun i : Fin m =>
      let p := panels[i.val]!
      if regret then ((if joint then p.joint else p.purchase).value : ℚ) / size i else 0
    let z := (g.num : ℚ) / g.den
    let E := g.actions.map (select 1)
    let T := g.actions.map (select 2)
    let x := fun (k : Nat) (b : Fin n) (s : Signal) =>
      (((g.allocation[k]!)[b.val]!)[s.val]! : ℚ) / g.scale
    unless ActivationRobust.check seen pE pB (cost combined.expand_cost) (cost combined.buy_cost)
        r (fun a : Fin l => E[a.val]!) (fun a : Fin l => T[a.val]!) π z w (x 0) (x 1) do
      throw <| IO.userError s!"Nonoptimal lottery, joint {joint}, regret {regret}"

end RobustCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected a list of robust fits"
  let suites : Array RobustCertificate.Suite ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  if suites.isEmpty then throw <| IO.userError "No fits"
  for s in suites do
    if s.panels.isEmpty then throw <| IO.userError "Missing panels"
    RobustCertificate.verify s.panels s.purchase false
    RobustCertificate.verify s.panels s.joint true
  IO.println s!"Verified all references and {4*suites.size} robust policies"
