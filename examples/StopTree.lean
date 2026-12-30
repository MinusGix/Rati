import Lean

/-! Shared format for decision trees in the stopping benchmarks. -/

namespace StopBenchmark

abbrev Tree := Array (Array Nat)

/-- Branches are [feature, threshold, child if ≤, child if >]. Leaves are
[0,0,b,b] with b = 1 for continue or b = 0 for stop. -/
def validateTree (tree : Tree) : IO Unit := do
  if tree.isEmpty || tree.size > 4095 then throw <| IO.userError "Invalid tree size"
  for i in [:tree.size] do
    let #[feature, _, left, right] := tree[i]!
      | throw <| IO.userError "Expected four columns"
    if left == right then
      unless tree[i]! == #[0, 0, 0, 0] || tree[i]! == #[0, 0, 1, 1] do
        throw <| IO.userError "Malformed leaf"
    else if feature ≥ 22 || left ≤ i || right ≤ i || left ≥ tree.size || right ≥ tree.size then
      throw <| IO.userError "Invalid tree edge or feature"

def decideTree (tree : Tree) (features : Array Nat) : Bool := Id.run do
  let mut i := 0
  for _ in [:tree.size] do
    let row := tree[i]!
    if row[2]! == row[3]! then return row[2]! == 1
    i := if features[row[0]!]! ≤ row[1]! then row[2]! else row[3]!
  panic! "Invalid tree"

/-- Character counts on the binders and type only. Index 0 is the length
in Unicode code points and index 21 holds the supplied extra scalar. -/
def extract (header : String) (extra : Nat) : Array Nat := Id.run do
  let mut v := Array.replicate 22 0
  for c in header.toList do
    let i : Nat := match c with
      | '{' | '[' => 1
      | '→' | '↦' => 2
      | '∀' => 3
      | '∃' => 4
      | '↔' => 5
      | '=' => 6
      | '≠' => 7
      | '≤' => 8
      | '<' => 9
      | '∈' => 10
      | '∧' => 11
      | '∨' => 12
      | '¬' => 13
      | '.' => 14
      | '*' => 15
      | '+' => 16
      | ':' => 18
      | '(' => 19
      | _ => if c.isDigit then 17 else if c.isUpper then 20 else 0
    if i != 0 then v := v.modify i (· + 1)
  return (v.set! 0 header.length).set! 21 extra

end StopBenchmark
