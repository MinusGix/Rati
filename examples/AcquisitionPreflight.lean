import examples.SourceReuseCore

/-!
Eligibility of supplied-lemma workloads without running target tactics.
The source replay checks the statement text and exact type of *every* position.
All types are elaborated independently before the helper's original declaration.
-/

open Lean Elab ProofBenchmark SourceReuse

namespace AcquisitionPreflight

/-- Check that the paid theorem can register as an unconditional equation or iff.
This constructs the rule without applying it to any target. -/
def rule (ty : Expr) : MetaM (Array Name) := do
  Meta.forallTelescope ty fun xs body => do
    for x in xs do
      unless (← x.fvarId!.getDecl).binderInfo.isInstImplicit do
        if ← Meta.isProof x then throwError "Helper requires a proof premise"
    unless body.isAppOfArity ``Eq 3 || body.isAppOfArity ``Iff 2 do
      throwError "Expected an equation or iff"
    let rules ← Meta.mkSimpTheoremFromConst helper (checkLhs := true)
    if rules.isEmpty then throwError "No simplifier rule produced"
    return body.appFn!.appArg!.getUsedConstants

def checkBlock (base : Command.State) (p : Plan) : IO (Array (Array Expr)) := do
  if base.env.contains helper || base.env.contains target ||
      base.env.contains `ratiSourcePredicate then throw <| IO.userError "Name clash"
  let g := p.goals[0]!
  let given := "theorem _root_." ++ helper.toString ++ g.header ++ " :=" ++ p.suppliedProof
  let paid ← runOne base given p.cap
  let some (.thmInfo t) := paid.env.toKernelEnv.find? helper
    | throw <| IO.userError s!"Missing supplied lemma: {← errors paid.messages}"
  if paid.messages.hasErrors || t.value.hasSorry || t.type.hasSorry then
    throw <| IO.userError s!"Invalid supplied lemma: {← errors paid.messages}"
  let (lhs, _, _) ← (rule t.type).toIO {fileName := "<rule>", fileMap := default}
    {env := paid.env}
  let mut seen := #[]
  let mut types := #[]
  for i in [:p.goals.size] do
    let goal := p.goals[i]!
    if goal.offset != i then throw <| IO.userError "Non-contiguous plan"
    let decl := base.scopes.head!.currNamespace ++ goal.target.toName
    if base.env.contains decl || paid.env.contains decl then
      throw <| IO.userError s!"Declaration leaked: {decl}"
    let pred ← statement base p.predicates[i]! p.cap
    if i == 0 && t.type != pred then throw <| IO.userError "Helper type mismatch"
    types := types.push #[pred]
    seen := seen.push (pred.getUsedConstants.map toString)
  IO.println ("SYMBOLS " ++ (toJson (lhs.map toString, seen)).compress)
  return types

end AcquisitionPreflight

unsafe def main (args : List String) : IO Unit := do
  let [path, manifest] := args | throw <| IO.userError "Expected a Mathlib file and a plan"
  let p : Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  unless p.goals.size ≥ 6 && p.goals.size == p.predicates.size do
    throw <| IO.userError "Expected one helper and at least five targets"
  let saved ← IO.mkRef (#[] : Array (Array Expr))
  replay path p.source.toName p.goals 0 fun base g _ first => do
    if first then saved.set (← AcquisitionPreflight.checkBlock base p)
    return (← saved.get)[g.offset]!
  IO.println s!"ELIGIBLE {p.source} {p.goals.size - 1}"
