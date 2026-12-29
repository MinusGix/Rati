import examples.ProofBenchCore

/-!
One paid lemma in a natural Mathlib proof block. All trials run inside the
callback immediately before the helper's source declaration. Later callbacks
only supply saved receipts to the independent original-source type check.
-/

open Lean Elab ProofBenchmark

namespace SourceReuse

structure Plan where
  source : String
  unfoldKey : Option String
  goals : Array Goal
  predicates : Array String
  suppliedProof : String
  repeats : Nat
  cap : Nat
  deriving FromJson

structure Bill where
  status : String
  heartbeats : Nat
  wall_ns : Nat
  used : Bool := false
  diagnostic : String := ""
  deriving ToJson

def skip : Bill := ⟨"skipped", 0, 0, false, ""⟩

def helper := `ratiSourceHelper
def target := `ratiSourceTarget
def arms := #["direct", "unfold", "purchase"]
def routes := #["direct", "unfold_direct", "purchase_direct", "purchase_then_unfold",
  "unfold_then_purchase", "purchase_then_unfold_only"]

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println ("C1 " ++ (Json.mkObj fields).compress)

/-- In the follow-up, backtracking shares one command, its state and its cap.
Charge both ex ante lookups when a route can use either rule. -/
def combinedScript (base : Command.State) (action : String) (unfoldKey : Name) : IO String := do
  let keys ← match action with
    | "unfold_direct" => pure [unfoldKey]
    | "purchase_direct" => pure [helper]
    | "purchase_then_unfold" | "purchase_then_unfold_only" => pure [helper, unfoldKey]
    | "unfold_then_purchase" => pure [unfoldKey, helper]
    | _ => throw <| IO.userError "Unknown action"
  let mut proof := " by first"
  for key in keys do
    unless (base.env.toKernelEnv.find? key).isSome do throw <| IO.userError "Missing rule"
    proof := proof ++ s!" | (solve | simp_all [{key}])"
  if action != "purchase_then_unfold_only" then
    proof := proof ++ " | rfl | (solve | simp) | grind"
  return proof

/-- A simplifier can prove the target through a fresh private declaration,
e.g. `ratiSourceTarget._simp_1`. Follow proof terms introduced by this
command until the purchased theorem or an older declaration is reached.
The dependency audit runs after the timed direct kernel receipt. -/
def usesHelper (before after : Kernel.Environment) (name : Name) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut pending := [name]
  repeat
    let n :: rest := pending | return false
    pending := rest
    if n == helper then return true
    if seen.contains n || (before.find? n).isSome then continue
    seen := seen.insert n
    let some info := after.find? n | continue
    let some value := info.value? (allowOpaque := true) | continue
    pending := value.getUsedConstants.toList ++ pending
  return false

/-- Measure lookup, choosing the script, elaboration, kernel check and receipt.
Only the supplied proof's result may become the state for a subsequent trial. -/
def check (base : Command.State) (header action supplied : String) (cap : Nat)
    (unfoldKey := `List.rotate) :
    IO (Command.State × Option Expr × Bill) := do
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  let setup := action == "setup"
  let name := if setup then helper else target
  let proof ← match action with
    | "setup" => pure supplied
    | "direct" => pure " by first | rfl | (solve | simp) | grind"
    | "unfold" | "purchase" =>
      let key := if action == "purchase" then helper else `List.rotate
      unless (base.env.toKernelEnv.find? key).isSome do throw <| IO.userError "Missing rule"
      pure s!" by simp_all [{key}]"
    | _ => combinedScript base action unfoldKey
  let script := "theorem _root_." ++ name.toString ++ header ++ " :=" ++ proof
  let s ← runOne base script cap
  let receipt := match s.env.toKernelEnv.find? name with
    | some (.thmInfo t) =>
      if s.messages.hasErrors || t.value.hasSorry || t.type.hasSorry then none
      else some (t.type, (t.value.find? (·.isConstOf helper)).isSome)
    | _ => none
  let cost := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  let errs ← errors s.messages
  let stalled (msg : String) := msg.contains "`simp_all` made no progress" ||
    msg.contains "simp_all made no progress"
  let status := if errs != [] && errs.all stalled then "failure" else classify errs receipt.isSome
  if status == "infrastructure" || (setup && receipt.isNone) then
    throw <| IO.userError s!"Invalid {action} trial on {header}: {errs}"
  let used := receipt.any Prod.snd ||
    (!setup && receipt.isSome && usesHelper base.env.toKernelEnv s.env.toKernelEnv name)
  if used && !action.contains "purchase" then throw <| IO.userError "Unexpected proof dependency"
  return (s, receipt.map Prod.fst, ⟨status, cost, time, used, ((errs.headD "").take 140).toString⟩)

/-- Even an unsolved target has its exact signature checked. Elaborate the
proposition as a predicate in the frozen environment, then compare the
quantified body with the source theorem type via the replay callback. -/
def quantified : Expr → Expr
  | .lam name type body bi => .forallE name type (quantified body) bi
  | e => e

def statement (base : Command.State) (decl : String) (cap : Nat) : IO Expr := do
  let s ← runOne base ("def _root_.ratiSourcePredicate" ++ decl) cap
  let some (.defnInfo pred) := s.env.toKernelEnv.find? `ratiSourcePredicate
    | throw <| IO.userError s!"Missing predicate: {← errors s.messages}"
  if s.messages.hasErrors || pred.value.hasSorry then
    throw <| IO.userError s!"Predicate failed: {← errors s.messages}"
  return quantified pred.value

def measure (base paid : Command.State) (g : Goal) (rep pos cap : Nat) : IO (Option Expr) := do
  let arm := arms[(g.offset + rep + pos) % arms.size]!
  let (first, extra) ← if arm == "direct" then pure (none, skip) else do
    let s := if arm == "purchase" then paid else base
    let (_, ty, cost) ← check s g.header arm "" cap
    pure (ty, cost)
  let (receipt, fallback) ← if first.isSome then pure (first, skip) else do
    let (_, ty, cost) ← check base g.header "direct" "" cap
    pure (ty, cost)
  emit [("phase", toJson "goal"), ("line", toJson g.line), ("arm", toJson arm),
    ("repeat", toJson rep), ("position", toJson pos), ("accepted", toJson receipt.isSome),
    ("extra", toJson extra), ("fallback", toJson fallback), ("used", toJson extra.used),
    ("heartbeats", toJson (extra.heartbeats + fallback.heartbeats)),
    ("wall_ns", toJson (extra.wall_ns + fallback.wall_ns))]
  return receipt

def combined (unfoldKey : Name) (base paid : Command.State) (g : Goal)
    (rep pos cap : Nat) : IO (Option Expr) := do
  let arm := routes[(g.offset + rep + pos) % routes.size]!
  let s := if arm.contains "purchase" then paid else base
  let (_, ty, bill) ← check s g.header arm "" cap unfoldKey
  emit [("phase", toJson "combined"), ("line", toJson g.line), ("arm", toJson arm),
    ("repeat", toJson rep), ("position", toJson pos), ("bill", toJson bill)]
  return ty

/-- Check the helper once per repetition. All subsequent goals use the same
pre-helper state or that state extended by just the purchased theorem. -/
def runBlock (base : Command.State) (p : Plan) (width : Nat)
    (sample : Command.State → Command.State → Goal → Nat → Nat → Nat → IO (Option Expr)) :
    IO (Array (Array Expr)) := do
  if base.env.contains helper || base.env.contains target then throw <| IO.userError "Name clash"
  let mut bought := #[]
  let mut types := #[]
  for rep in [:p.repeats] do
    let (s, some ty, bill) ← check base p.goals[0]!.header "setup" p.suppliedProof p.cap
      | throw <| IO.userError "Helper failed"
    bought := bought.push s
    types := types.push ty
    emit [("phase", toJson "setup"), ("repeat", toJson rep),
      ("line", toJson p.goals[0]!.line), ("bill", toJson bill)]
  let mut saved := #[types]
  for g in p.goals[1:] do
    let mut proofs := #[]
    for rep in [:p.repeats] do
      let some paid := bought[rep]? | throw <| IO.userError "Missing paid state"
      for pos in [:width] do
        if let some ty ← sample base paid g rep pos p.cap then
          proofs := proofs.push ty
    saved := saved.push proofs
  -- Original names are used solely for post-run validation.
  for g in p.goals do
    let old := base.scopes.head!.currNamespace ++ g.target.toName
    if base.env.contains old || bought.any (·.env.contains old) then
      throw <| IO.userError s!"Declaration leaked: {old}"
    let ty ← statement base p.predicates[g.offset]! p.cap
    saved := saved.set! g.offset (saved[g.offset]!.push ty)
  return saved

def block (base : Command.State) (p : Plan) (single : Bool) : IO (Array (Array Expr)) :=
  if single then
    runBlock base p routes.size (combined (p.unfoldKey.getD "List.rotate").toName)
  else runBlock base p arms.size measure

end SourceReuse
