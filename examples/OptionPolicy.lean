import examples.AcquisitionSignal

/-! Deployment table shared by the value checker and live prover. -/

open Lean

namespace OptionBenchmark

structure Node where
  next : Array Nat
  acquireNow : Bool
  myopic : Bool
  reuse : Bool
  deriving FromJson, Inhabited

structure Model where
  pooled : ActivationBenchmark.Fit
  nodes : Array Node
  deriving FromJson

def validate (m : Model) : IO Unit := do
  ActivationBenchmark.validate m.pooled
  let n := m.nodes.size
  if n < 3 then throw <| IO.userError "Missing histories"
  let width := #[1, 4, 16, 64][m.pooled.scope]!
  let mut counts := Array.replicate n 0
  for r in m.nodes, i in [:n] do
    unless r.next.size == width && (!r.myopic || r.acquireNow) && (!r.acquireNow || r.reuse) do
      throw <| IO.userError "Invalid decision"
    for j in r.next do
      if j == 1 then continue
      unless i != 1 && i < j && j < n do throw <| IO.userError "Bad transition"
      counts := counts.modify j (· + 1)
  unless (counts.extract 2 n).all (· == 1) do throw <| IO.userError "History is not a tree"

def arms := #["option", "myopic", "pooled", "shadow"]

def decideUse (m : Model) (arm signal cursor : Nat) (owned : Bool) : Nat × Bool :=
  if arm == 2 || cursor == 1 then
    (1, (if owned then m.pooled.sunk else m.pooled.repeated).contains signal)
  else
    let j := m.nodes[cursor]!.next[signal]!
    if j == 1 then
      (1, (if owned then m.pooled.sunk else m.pooled.repeated).contains signal)
    else
      let node := m.nodes[j]!
      (j, if owned then node.reuse else if arm == 1 then node.myopic else node.acquireNow)

end OptionBenchmark
