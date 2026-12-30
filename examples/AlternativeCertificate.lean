import Rati.Bridge.ActivationAlternatives
import Lean

/-!
# Verify the learned three-way decision and the two restricted fits

Every allocation is checked twice for each plan. The first checks the
original gain, the second the scaled gain after a deterministic tie break.
A restricted plan can be checked over the full action set by granting
the missing option zero gross and retaining its nonnegative fees.
-/

open Lean Rati.Bridge.ActivationAlternatives

namespace AlternativeCertificate

abbrev Signal := Fin 16
abbrev Allocations := Array (Array (Array Nat))

structure Table where
  seen : Array (Array Nat)
  expand : Array Int
  buy : Array Int
  expand_cost : Array Nat
  buy_cost : Array Nat
  deriving FromJson

structure Certificate where
  actions : Array Nat
  value : Nat
  ranked : Nat
  proof : Allocations
  tie : Allocations
  deriving FromJson

structure Fit where
  table : Table
  joint : Certificate
  lookup : Certificate
  purchase : Certificate
  deriving FromJson

def verify (t : Table) (cert : Certificate) (allowed : Nat) : IO Unit := do
  let n := t.seen.size
  let a := cert.actions
  if n == 0 || t.expand_cost.size != n || t.buy_cost.size != n ||
     t.expand.size != 16 || t.buy.size != 16 || a.size != 16 ||
     a.any (fun i => i > 2 || (allowed != 0 && i != 0 && i != allowed)) then
    throw <| IO.userError "Invalid dimensions or unavailable action"
  for row in t.seen do
    if row.isEmpty || row.any (· ≥ 16) || row.toList.eraseDups.length != row.size then
      throw <| IO.userError "Invalid block"
  let seen := fun b : Fin n => Finset.univ.filter fun j : Signal => t.seen[b.val]!.contains j.val
  let E := Finset.univ.filter fun j : Signal => a[j.val]! == 1
  let B := Finset.univ.filter fun j : Signal => a[j.val]! == 2
  for ties in #[false, true] do
    let x := if ties then cert.tie else cert.proof
    if x.size != 2 || x.any (fun m => m.size != n || m.any (·.size != 16)) then
      throw <| IO.userError "Invalid allocations"
    let unit : Nat := 3^16
    let scale : ℚ := if ties then 17*unit else 1
    let reward := fun (g : Array Int) (k : Nat) (s : Signal) =>
      let penalty : ℚ := if ties then unit + k*3^(15-s.val) else 0
      (if allowed == 0 || allowed == k then scale*g[s.val]! else 0) - penalty
    let pE := reward t.expand 1
    let pB := reward t.buy 2
    let cE := fun b : Fin n => scale*t.expand_cost[b.val]!
    let cB := fun b : Fin n => scale*t.buy_cost[b.val]!
    let alloc := fun (k : Nat) (b : Fin n) (s : Signal) => (((x[k]!)[b.val]!)[s.val]! : ℚ)
    let answer := if ties then cert.ranked else cert.value
    unless check seen pE pB cE cB E B (alloc 0) (alloc 1) &&
        decide (value seen pE pB cE cB E B = answer) do
      throw <| IO.userError s!"Nonoptimal plan, restriction {allowed}, tie break {ties}"

end AlternativeCertificate

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected one JSON file"
  let fits : Array AlternativeCertificate.Fit ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  if fits.isEmpty then throw <| IO.userError "Empty alternative ledger"
  for fit in fits do
    AlternativeCertificate.verify fit.table fit.joint 0
    AlternativeCertificate.verify fit.table fit.lookup 1
    AlternativeCertificate.verify fit.table fit.purchase 2
  IO.println s!"Verified {fits.size} panels with three plans and both objectives"
