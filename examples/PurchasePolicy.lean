import examples.StopTree

/-!
# Dispatch for the acquisition experiments

A decision receives two anonymous statements and two public counts.
No command environment, file identifier, proof text or future requests
enter the decision. The learner serializes exactly the cuts used in Lean.
-/

namespace PurchasePolicy

/-- Scope 0 uses a constant. Scope 1 reads the offer. Scope 2 also reads
the request. A leaf [0, 0, a, a] selects action a from a fixed menu. -/
structure Model where
  scope : Nat
  nodes : Array (Array Nat)
  deriving Lean.FromJson, Inhabited

def check (model : Model) (allowed : Array Nat) : IO Unit := do
  if model.scope > 2 || model.nodes.isEmpty || model.nodes.size > 63 then
    throw <| IO.userError "Bad model size or scope"
  let limit := #[0, 22, 46][model.scope]!
  for node in model.nodes, i in [:model.nodes.size] do
    let #[j, cut, left, right] := node | throw <| IO.userError "Expected four columns"
    if left == right then
      if j != 0 || cut != 0 || !allowed.contains left then
        throw <| IO.userError "Invalid action leaf"
    else if j ≥ limit || left ≤ i || right ≤ i ||
        left ≥ model.nodes.size || right ≥ model.nodes.size then
      throw <| IO.userError "Invalid child or observation index"

private def words (s : String) : List String :=
  ((s.splitToList fun c => !(c.isAlpha || c == '_')).filter (·.length > 1)).eraseDups

def observe (scope : Nat) (offer request : String) (count index : Nat) : Array Nat := Id.run do
  if scope == 0 then return #[]
  let x := StopBenchmark.extract offer count
  if scope == 1 then return x
  let xs := words offer
  let ys := words request
  return x ++ StopBenchmark.extract request index ++
    #[(xs.filter (ys.contains ·)).length, ys.length]

def choose (model : Model) (offer request : String) (count index : Nat) : Nat × Nat := Id.run do
  let x := observe model.scope offer request count index
  let mut i := 0
  for _ in [:model.nodes.size] do
    let row := model.nodes[i]!
    if row[2]! == row[3]! then return (row[2]!, i)
    i := if x[row[0]!]! ≤ row[1]! then row[2]! else row[3]!
  panic! "Invalid decision tree"

end PurchasePolicy
