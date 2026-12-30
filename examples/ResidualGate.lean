import examples.StopTree

/-!
A decision inside a running proof. Residual trees see the current expression,
its local context size, tactic progress and route. The statement control
sees the anonymous declaration header and route. State restored on
continuation is the state *before* the simplifier, as for native backtracking.
-/

open Lean Elab Tactic StopBenchmark

namespace Residual

def cheapSize := 10

def ordered (n : Name) : Bool := n == ``LE.le || n == ``LT.lt || n == ``GE.ge || n == ``GT.gt

def connective (n : Name) : Bool := n == ``And || n == ``Or || n == ``Not

def cheap (reuse progressed : Bool) (remaining : Nat) (t : Expr) : Array Nat :=
  let head := t.getAppFn.constName?.getD .anonymous
  #[reuse.toNat, progressed.toNat, remaining, (head == ``Eq).toNat, (head == ``Iff).toNat,
    t.isForall.toNat, (ordered head).toNat, (connective head).toNat,
    (head == ``Membership.mem).toNat, (head == ``Exists).toNat]

/-- Preorder traversal of at most 512 expression nodes, counting occurrences
including implicit arguments. Only a small, fixed vocabulary is recognized.
The tree never sees the actual names of constants or variables. -/
@[noinline] def refine (xs : Array Nat) (ctx : LocalContext) (goal : Expr) : Array Nat := Id.run do
  let mut v := xs ++ #[ctx.size, goal.approxDepth.toNat, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  let mut pending := [goal]
  for i in [:512] do
    let e :: rest := pending | return v.set! 12 i
    pending := rest
    match e with
    | .app f a => pending := f :: a :: rest
    | .lam _ t b _ | .forallE _ t b _ =>
      pending := t :: b :: rest
      v := v.modify 15 (· + 1)
    | .letE _ t a b _ =>
      pending := t :: a :: b :: rest
      v := v.modify 15 (· + 1)
    | .mdata _ t | .proj _ _ t => pending := t :: rest
    | .fvar _ => v := v.modify 13 (· + 1)
    | .bvar _ => v := v.modify 14 (· + 1)
    | .lit _ => v := v.modify 16 (· + 1)
    | .const n _ =>
      if n == ``HAdd.hAdd || n == ``HMul.hMul || n == ``HSub.hSub || n == ``HDiv.hDiv ||
          n == ``Neg.neg || n == ``HPow.hPow || n == ``HMod.hMod then
        v := v.modify 17 (· + 1)
      else if ordered n then v := v.modify 18 (· + 1)
      else if n == ``Eq || n == ``Ne then v := v.modify 19 (· + 1)
      else if n == ``Membership.mem then v := v.modify 20 (· + 1)
      else if connective n || n == ``Iff || n == ``Exists then v := v.modify 21 (· + 1)
    | _ => pure ()
  return v.set! 12 512

structure Request where
  key : Option Name
  tree : Tree
  eager : Bool
  header : Option String

structure Observation where
  features : Array Nat
  go : Bool
  cheapHb : Nat
  fineHb : Nat
  totalHb : Nat
  deriving ToJson

/-- Return whether this path queries any feature beyond the cheap prefix.
Stop at the first such node, without evaluating its children. -/
def needsFine (tree : Tree) (xs : Array Nat) : Bool := Id.run do
  let mut i := 0
  for _ in [:tree.size] do
    let row := tree[i]!
    if row[2]! == row[3]! then return false
    if row[0]! ≥ xs.size then return true
    i := if xs[row[0]!]! ≤ row[1]! then row[2]! else row[3]!
  panic! "Invalid tree"

def inspect (req : Request) (progress : Bool) (first : MVarId) (count : Nat) :
    TacticM Observation := do
  let start ← IO.getNumHeartbeats
  if let some header := req.header then
    let xs := extract header req.key.isSome.toNat
    let charged := (← IO.getNumHeartbeats) - start
    let go := decideTree req.tree xs
    return ⟨xs, go, charged, 0, (← IO.getNumHeartbeats) - start⟩
  let decl ← first.getDecl
  let t := (← instantiateMVars decl.type).consumeMData
  let xs := cheap req.key.isSome progress count t
  let afterCheap ← IO.getNumHeartbeats
  let mut features := xs
  let mut bill := 0
  if req.eager || needsFine req.tree xs then
    let beginFine ← IO.getNumHeartbeats
    features := refine xs decl.lctx t
    bill := (← IO.getNumHeartbeats) - beginFine
  let go := decideTree req.tree features
  let cost := (← IO.getNumHeartbeats) - start
  return ⟨features, go, afterCheap - start, bill, cost⟩

def stopped := "Rati stopped after simplification"

/-- A failed simplifier rolls back automatically in TacticM. A successful
partial rewrite leaves a residual goal available until the explicit restore.
An unsolved branch that we decline never gets a second theorem command. -/
def afterSimp (input : IO.Ref Request) (output : IO.Ref (Option Observation)) : Tactic :=
    fun _ => do
  let req ← input.get
  let original ← saveState
  let progress ← try
      match req.key with
      | some key => evalTactic (← `(tactic| simp_all [$(mkIdent key):ident]))
      | none => evalTactic (← `(tactic| simp))
      pure true
    catch ex =>
      if ex.isInterrupt || ex.isMaxRecDepth then throw ex
      pure false
  let first :: rest ← getUnsolvedGoals | return
  if (← output.get).isSome then throwError "Repeated residual decision"
  let seen ← inspect req progress first (rest.length + 1)
  output.set (some seen)
  unless seen.go do throwError stopped
  original.restore
  if req.key.isSome then
    evalTactic (← `(tactic| first | rfl | (solve | simp) | grind))
  else evalTactic (← `(tactic| grind))

/-- Register a single keyword before importing the source. The references are
local to a synchronous replay process and are reset before each attempt. -/
def register (input : IO.Ref Request) (output : IO.Ref (Option Observation)) : IO Unit := do
  let k := `Lean.Parser.Tactic.ratiInspectResidual
  Parser.addBuiltinParser `tactic k true (Parser.node k (Parser.symbol "ratiInspectResidual")) 1024
  tacticElabAttribute.addBuiltin k `Residual.afterSimp (afterSimp input output)

end Residual
