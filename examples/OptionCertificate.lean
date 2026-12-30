import examples.OptionPolicy
import Rati.Bridge.AcquisitionOption

/-!
# Replay the backward pass independently in Lean

Rebuild the forest from block paths, without using the Python prefix counts,
edges or optimization ledger. Verify the actions for both ownership states at
every history, including states not reached by the optimizing policy.
-/

open Lean Rati.Bridge.AcquisitionOption

namespace OptionCertificate

structure Path where
  labels : List Nat
  gains : List Int
  setup : Nat
  deriving FromJson

structure Fit where
  model : OptionBenchmark.Model
  paths : List Path
  optimum : Int
  deriving FromJson

def forest : Nat → List Path → Forest Nat
  | 0, _ => .nil
  | n+1, paths =>
    let labels := (paths.filterMap (·.labels.head?)).eraseDups
    labels.foldr (fun s rest =>
      let subset := paths.filter (·.labels.head? == some s)
      let gross := (subset.map fun x => x.gains.head!).sum
      let cost := (subset.map (·.setup)).sum
      let later := subset.map fun x => {x with labels := x.labels.tail, gains := x.gains.tail}
      .cons ⟨s, gross, cost⟩ (forest n later) rest) .nil

def check (m : OptionBenchmark.Model) :
    (t : Forest Nat) → t.Plan → Nat → IO Nat
  | .nil, _, _ => pure 0
  | .cons r f g, a, parent => do
    let (j, buy) := OptionBenchmark.decideUse m 0 r.signal parent false
    let (_, reuse) := OptionBenchmark.decideUse m 0 r.signal parent true
    let (_, myopic) := OptionBenchmark.decideUse m 1 r.signal parent false
    if j == 1 || buy != (a.1 false).1 || reuse != (a.1 true).1 ||
        myopic != decide (r.setup < r.gross) then
      throw <| IO.userError s!"Wrong action for history {j}"
    let children ← check m f (a.1 false).2 j
    let siblings ← check m g a.2 parent
    return 1 + children + siblings

def verify (fit : Fit) : IO Unit := do
  let m := fit.model
  OptionBenchmark.validate m
  let width := m.nodes[0]!.next.size
  for p in fit.paths do
    if p.labels.isEmpty || p.labels.length != p.gains.length || p.labels.any (· ≥ width) then
      throw <| IO.userError "Malformed training path"
  let depth := fit.paths.foldl (fun n p => max n p.labels.length) 0
  let t := forest depth fit.paths
  unless t.checkFees do throw <| IO.userError "Inconsistent fees"
  let (v, a) := t.solve
  let count ← check m t a 0
  unless count + 2 == m.nodes.size && v.waiting == fit.optimum &&
      t.run a false == v.waiting && t.run a true == v.owned do
    throw <| IO.userError "Unreachable history or wrong optimum"
  IO.println s!"Verified {count} histories for {fit.paths.length} blocks, optimum {v.waiting}"

end OptionCertificate

def main (args : List String) : IO Unit := do
  let [input] := args | throw <| IO.userError "Expected a JSON option fit"
  OptionCertificate.verify (← PurchaseBenchmark.readJson input)
