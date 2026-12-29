import examples.MinedBoundsCore

/-!
Look for a previously proved version of each proposed bound before buying it.
The local index uses theorem types from the current file. A small fixed list
also permits generic theorems inherited from earlier modules. Retrieval only
returns names. Applying the original lemmas remains the downstream prover's job.
-/

open Lean Elab Meta BundleSearch MinedBounds

namespace BoundRetrieval

private def catalogue : Array Name :=
  #[`sup_le_iff, `le_inf_iff, `max_le_iff, `le_min_iff, `lcm_dvd_iff, `dvd_gcd_iff]

private def shape (ci : ConstantInfo) (imported := false) : Option Pattern := do
  -- Lean's module interface represents imported theorems as axioms when
  -- it omits their proofs. Allow this only for imported catalogue entries.
  match ci with
  | .thmInfo _ => pure ()
  | .axiomInfo _ => guard imported
  | _ => none
  let k := ci.name
  guard (!k.isInternal && !isPrivateName k && !k.hasMacroScopes)
  let t := ci.type.getForallBody
  guard (t.isAppOfArity ``Iff 2 && t.appArg!.isAppOfArity ``And 2)
  query t

private def accessible (k : Name) : MetaM Bool := do
  let env ← getEnv
  let names := ResolveName.resolveGlobalName env (← getOptions) (← getCurrNamespace)
    (← getOpenDecls) k
  unless names == [(k, [])] do return false
  let .ok id := Parser.runParserCategory env `term k.toString | return false
  return id.isIdent && id.getId == k

/-- Recover the two inputs and the common bound from the left of the iff. -/
private def arguments (left : Bool) (body : Expr) : Option (Array Expr) := do
  let some r := binary? body.appFn!.appArg! | none
  let (term, z) := r.sides left
  let some op := binary? term | none
  return #[op.left, op.right, z]

/-- Try to use the existing theorem as a proof of the entire proposed body.
Aligning operands first handles renamed or permuted binders. Typeclass search
can specialize an abstract rule to the concrete carrier of the proposal. -/
private def proves (k : Name) (left : Bool) (body : Expr) (args : Array Expr) : MetaM Bool :=
  withNewMCtxDepth do
    let decl ← mkConstWithFreshMVarLevels k
    let (xs, bis, t) ← forallMetaTelescope (← inferType decl)
    let some src := arguments left t | return false
    for x in src, a in args do
      unless ← isDefEq (← inferType x) (← inferType a) do return false
      unless ← isDefEq x a do return false
    unless ← withTransparency .all <| isDefEq t body do
      for x in xs, bi in bis do
        if bi.isInstImplicit && !(← x.mvarId!.isAssigned) then
          let some inst ← synthInstance? (← instantiateMVars (← inferType x)) | return false
          unless ← isDefEq x inst do return false
    let pr ← instantiateMVars (mkAppN decl xs)
    if pr.hasMVar then return false
    unless ← withTransparency .all <| isDefEq (← inferType pr) body do return false
    Meta.check pr
    accessible k

private def lookup (cs : Array Candidate) : MetaM (Array (Option Name)) := do
  let prefixEnv ← getEnv
  let env := prefixEnv.toKernelEnv
  let current := env.constants.foldStage2 (fun acc k ci =>
    match shape ci with
    | some p => acc.push (k, p)
    | none => acc) (#[] : Array (Name × Pattern))
  let current := current.qsort fun a b => a.1.lt b.1
  let generic := catalogue.filterMap fun k => do
    let p ← shape (← env.find? k) (prefixEnv.getModuleIdxFor? k).isSome
    return (k, p)
  cs.mapM fun c => do
    let some p := query c.statement | return none
    let exactOp := current.filter fun (_, q) => q.op == p.op
    forallTelescope c.statement fun _ body => do
      let some args := arguments p.left body | return none
      for (k, q) in exactOp ++ generic do
        if p.rel != q.rel || p.left != q.left then continue
        if ← proves k p.left body args then return some k
      return none

/-- One slot per candidate. Prefer local theorems on the same operation,
in name order, then the fixed catalogue in its declared order. A miss says
only that this restricted search did not find a usable specialization. -/
def find (s : Command.State) (cs : Array Candidate) : IO (Array (Option Name)) := do
  if cs.isEmpty then return #[]
  let scope := s.scopes.head!
  let (found, _, _) ← (lookup cs).toIO
    { fileName := "<retrieval>", fileMap := default, options := scope.opts,
      currNamespace := scope.currNamespace, openDecls := scope.openDecls,
      initHeartbeats := ← IO.getNumHeartbeats } { env := s.env }
  return found

end BoundRetrieval
