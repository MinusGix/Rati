import examples.PurchaseCore

/-! Signals shared by the activation set and the policy with memory. -/

open Lean

namespace ActivationBenchmark

structure Fit where
  scope : Nat
  shared : Array Nat
  repeated : Array Nat
  sunk : Array Nat
  deriving FromJson

def validate (m : Fit) : IO Unit := do
  let some width := #[1, 4, 16, 64][m.scope]? | throw <| IO.userError "Bad vocabulary"
  for ids in #[m.shared, m.repeated, m.sunk] do
    if ids.any (· ≥ width) || ids.toList.eraseDups.length != ids.size then
      throw <| IO.userError "Bad trigger set"
  unless m.repeated.all m.shared.contains && m.shared.all m.sunk.contains do
    throw <| IO.userError "Unnested sets"

/-- Remove the initial binders, then stop on the first literal equality
or biconditional delimiter. An approximation to syntax, not elaboration. -/
def lhs (s : String) : String := Id.run do
  let mut depth := 0
  let mut offset := 0
  for c in s.toList, i in [:s.length] do
    if "([{".contains c then depth := depth + 1
    if ")]}".contains c then depth := depth - 1
    if c == ':' && depth == 0 then
      offset := i + 1
      break
  let body := (s.drop offset).toString
  let first := (body.splitOn " = ").headD ""
  return (first.splitOn " ↔ ").headD ""

def operators := "∈∉∪∩⊔⊓∅≤<≠∣•^+-*/∑∏↑↓01⊤⊥×∘⊕∼↦"

def tokens (s : String) : List String := Id.run do
  let mut result := []
  let mut word := ""
  for c in s.toList do
    if c.isAlpha || c == '_' then
      word := word.push c
    else
      if word.length ≥ 2 then result := word :: result
      if operators.contains c then result := String.singleton c :: result
      word := ""
  if word.length ≥ 2 then result := word :: result
  return result.eraseDups

def signal (scope : Nat) (offer request : String) (index : Nat) : Nat := Id.run do
  if scope == 0 then return 0
  let words := tokens (lhs offer)
  let query := tokens request
  let hits := (words.filter query.contains).length
  let mut j := if words.isEmpty then 0 else if hits == 0 then 1
    else if hits == words.length then 3 else 2
  if scope ≥ 2 then
    if offer.contains '↔' then j := j + 4
    if request.length > offer.length then j := j + 8
  if scope ≥ 3 then
    if index ≤ 2 then j := j + 16
    if request.contains '↔' then j := j + 32
  return j

end ActivationBenchmark
