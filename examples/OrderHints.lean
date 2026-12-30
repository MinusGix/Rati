import Lean

/-!
# Nominate a pair of bounds and a combining rule from the current file

The selector gets only an elaborated proposition and the kernel environment
before that statement. It does not receive a target name, proof, table of
operation names or later goals. This is a syntactic heuristic. Lean still
checks the resulting proof. See `bundle_search.py`.
-/

open Lean Elab Tactic

namespace BundleSearch

structure Binary where
  head : Name
  left : Expr
  right : Expr

/-- Match the final two arguments, skipping implicit parameters of either head. -/
def binary? (e : Expr) : Option Binary := do
  let .app f y := e.consumeMData | none
  let .app g x := f.consumeMData | none
  return ⟨← g.getAppFn.constName?, x.consumeMData, y.consumeMData⟩

def Binary.sides (r : Binary) (left : Bool) : Expr × Expr :=
  if left then (r.left, r.right) else (r.right, r.left)

structure Pattern where
  rel : Name
  op : Name
  left : Bool

/-- Extract R and * from the first half of R (x * y) z ↔ ... or its dual. -/
def query (goal : Expr) : Option Pattern := do
  let ty := goal.getForallBody
  let some eqv := binary? ty | none
  guard (eqv.head == ``Iff)
  let some r := binary? eqv.left | none
  let bare := fun x : Expr => x.isBVar || x.isFVar
  let left := bare r.right
  let (compound, other) := r.sides left
  let some op := binary? compound | none
  guard (bare op.left && bare op.right && bare other)
  return ⟨r.head, op.head, left⟩

/-- Recognize the two injections and the binary inference rule.
In the dual, reverse both endpoint orientations throughout. -/
def role (p : Pattern) (t : Expr) : Option Nat := do
  let mut ds := #[]
  let mut body := t
  repeat
    let .forallE _ d b _ := body | break
    ds := ds.push d
    body := b
  let r ← binary? body
  guard (r.head == p.rel)
  let (term, z) := r.sides p.left
  if term.isBVar then
    let op ← binary? z
    guard (op.head == p.op && op.left.isBVar && op.right.isBVar && op.left != op.right)
    if term == op.left then return 0
    guard (term == op.right)
    return 1
  let op ← binary? term
  guard (op.head == p.op && op.left.isBVar && op.right.isBVar && z.isBVar && ds.size ≥ 2)
  -- Move the two premise types under the remaining binders before comparing variables.
  let first ← binary? (ds[ds.size - 2]!.liftLooseBVars 0 2)
  let second ← binary? (ds[ds.size - 1]!.liftLooseBVars 0 1)
  guard (first.head == p.rel && second.head == p.rel)
  guard (first.sides p.left == (op.left, z) && second.sides p.left == (op.right, z))
  return 2

/-- Abstain on missing or ambiguous roles. Collect all candidates without
looking at the proof bodies. Imported constants are outside this search. -/
def nominate (env : Kernel.Environment) (p : Pattern) : Nat × Array (Array Name) :=
  env.constants.foldStage2 (fun (n, names) key info =>
    (n+1, match info with
    | .thmInfo thm =>
      match role p thm.type with
      | some i => names.modify i (·.push key)
      | none => names
    | _ => names)) (0, #[#[], #[], #[]])

structure Selection where
  scanned : Nat
  roles : Array (Array Name)
  work : Nat

/-- Use an unambiguous triple, otherwise fall back to ordinary grind. -/
def solve (record : Selection → TacticM Unit) : Tactic := fun _ => withMainContext do
  let hb ← IO.getNumHeartbeats
  let ty ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  let (count, choices) := match query ty with
    | some p => nominate env.toKernelEnv p
    | none => (0, #[])
  let mut params : TSyntaxArray ``Parser.Tactic.grindParam := #[]
  if choices.size == 3 && choices.all (·.size == 1) then
    for cs in choices do
      params := params.push (← `(Parser.Tactic.grindParam| $(mkIdent cs[0]!):ident))
  let work := (← IO.getNumHeartbeats) - hb
  record ⟨count, choices, work⟩
  if params.isEmpty then evalTactic (← `(tactic| grind))
  else evalTactic (← `(tactic| grind [$params,*]))

/-- Search the current file by type for bounds of a binary operation,
then call grind on the current goal. Imported lemmas are not indexed. -/
elab "rati_grind_bounds" : tactic => do solve (fun _ => pure ()) (← getRef)

end BundleSearch
