import Lean

/-!
Synchronous measurements for `proof_benchmark.py`. One process per source file,
one untouched Lean command state per sampled declaration. Each action receives a
copy of that state and a file map containing only its anonymous candidate script.
We use ordinary theorem declarations and inspect the kernel environment, never
success traces or the truth of an easier proposition.
-/

open Lean Elab

namespace ProofBenchmark

structure Goal where
  line : Nat
  start : Nat
  header : String
  target : String
  offset : Nat
  deriving FromJson, Inhabited

def methods : Array (String × String) := #[
  ("rfl", "rfl"), ("simp", "simp"), ("grind", "grind"),
  ("rfl_grind", "first | rfl | grind"),
  ("rfl_simp_grind", "first | rfl | (solve | simp) | grind")]

def errors (log : MessageLog) : IO (List String) := do
  let errors := log.toList.filter fun msg => msg.severity == .error
  errors.mapM fun msg => msg.data.toString

def classify (errs : List String) (accepted : Bool) : String :=
  if errs.isEmpty then if accepted then "accepted" else "infrastructure"
  else if errs.any fun msg => msg.contains "maximum number of heartbeats" ||
      msg.contains "(kernel) deterministic timeout" then "capped"
  else if errs.all fun msg => ["unsolved goals", "Tactic `rfl` failed",
      "`grind` failed", "`simp` made no progress"].any (msg.contains ·)
    then "failure"
  else "infrastructure"

def candidate : Name := `ratiA2Candidate

/-- Parse and elaborate one command without the frontend's editor and lint tasks. -/
def runOne (s : Command.State) (script : String) (cap : Nat) : IO Command.State := do
  let input := Parser.mkInputContext script "<candidate>"
  let scope := s.scopes.head!
  let opts := maxHeartbeats.set (Elab.async.set scope.opts false) cap
  let (cmd, _, messages) := Parser.parseCommand input
    { env := s.env, options := opts, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls } {} {}
  if messages.hasErrors || cmd.hasMissing then
    throw <| IO.userError s!"Invalid action syntax: {← errors messages}"
  let initial : Command.State := { s with
    messages := {}, scopes := {scope with opts} :: s.scopes.tail,
    infoState := { enabled := false }, traceState := {}, snapshotTasks := #[]}
  let ctx : Command.Context := {
    fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }
  match ← EIO.toIO' <| (Command.elabCommand cmd ctx).run initial with
  | .error e => throw <| IO.userError (← e.toMessageData.toString)
  | .ok (_, result) => return result

/-- Charge method dispatch, parsing the statement and action, elaboration, kernel
checking and receipt. Format diagnostic text and write the log after stopping. -/
def attempt (s : Command.State) (line : Nat) (header : String) (offset rep pos : Nat)
    (cap := 200000) : IO (Option Expr) := do
  let beginNs ← IO.monoNanosNow
  let beginHb ← IO.getNumHeartbeats
  let (method, action) := methods[(offset + rep + pos) % methods.size]!
  let result ← runOne s ("theorem _root_.ratiA2Candidate" ++ header ++ " := by " ++ action) cap
  let receipt := match result.env.toKernelEnv.find? candidate with
    | some (.thmInfo thm) =>
      if !result.messages.hasErrors && !thm.value.hasSorry && !thm.type.hasSorry
      then some thm.type else none
    | _ => none
  let hb := (← IO.getNumHeartbeats) - beginHb
  let ns := (← IO.monoNanosNow) - beginNs
  let errs ← errors result.messages
  let status := classify errs receipt.isSome
  let msg := (errs.headD "").take 160
  IO.println <| "A2 " ++ (Json.mkObj [
    ("line", toJson line), ("method", toJson method), ("repeat", toJson rep),
    ("position", toJson pos), ("status", toJson status), ("cap", toJson cap),
    ("heartbeats", toJson hb), ("wall_ns", toJson ns), ("diagnostic", toJson msg.toString)
  ]).compress
  return receipt

def measure (s : Command.State) (goal : Goal) (rounds : Nat) (first : Bool) :
    IO (Array Expr) := do
  if s.env.contains candidate then throw <| IO.userError "Candidate escaped rollback"
  let mut proofs := #[]
  for rep in [:rounds] do
    if first then
      for pos in [:methods.size] do
        let _ ← attempt s 0 " : (1 : Nat) = 1" goal.offset rep pos
        let _ ← attempt s 1 " : False" goal.offset rep pos
        let _ ← attempt s 2 " : (1 : Nat) = 1" goal.offset rep pos 1
        let _ ← attempt s 3 " (n : Nat) : n + 1 = 1 + n" goal.offset rep pos
    for pos in [:methods.size] do
      if let some ty ← attempt s goal.line goal.header goal.offset rep pos then
        proofs := proofs.push ty
  return proofs

/-- Check the statement of every goal, even if all actions failed. This runs
after measurement, using Lean's parser on the original unmodified source. -/
def checkStatement (cmd : Syntax) (goal : Goal) : IO Unit := do
  let some sig := cmd.find? (·.isOfKind ``Parser.Command.declSig)
    | throw <| IO.userError s!"Missing declaration signature at {goal.line}"
  let some source := sig.getSubstring? (withLeading := false) (withTrailing := false)
    | throw <| IO.userError s!"Missing source range at {goal.line}"
  unless source.toString.trimAscii == goal.header.trimAscii do
    throw <| IO.userError s!"Statement mismatch at {goal.line}"

/-- Process the original commands in order, dispatching a measurement immediately
before a selected declaration. The proof and target name never enter runOne.
The unsafe initializer hook loads Lean syntax and tactics from the pinned imports.
It does not change kernel checking. -/
unsafe def replay (path : String) (mod : Name) (goals : Array Goal) (rounds : Nat)
    (sample : Command.State → Goal → Nat → Bool → IO (Array Expr) := measure) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path
  let (header, ps, log) ← Parser.parseHeader ctx
  let opts := Elab.async.set {} false
  let (env, log) ← processHeader header opts log ctx (trustLevel := 0) (mainModule := mod)
  if log.hasErrors then throw <| IO.userError s!"Header: {← errors log}"
  if (env.getModuleIdx? mod).isSome then throw <| IO.userError "Target module imported"
  let mut state : Frontend.State := {
    commandState := Command.mkState env {} opts, parserState := ps, cmdPos := ps.pos }
  let mut next := 0
  repeat
    let before := state.commandState
    let line := (ctx.fileMap.toPosition state.parserState.pos).line
    let mut types := #[]
    let matched := next < goals.size && line == goals[next]!.start
    if matched then
      types ← sample before goals[next]! rounds (next == 0)
    let (done, after) ← (Frontend.processCommand.run {inputCtx := ctx}).run state
    state := after
    if state.commandState.messages.hasErrors then
      throw <| IO.userError s!"Source line {line}: {← errors state.commandState.messages}"
    if matched then
      checkStatement state.commands.back! goals[next]!
      let name := goals[next]!.target
      let ns := before.scopes.head!.currNamespace
      let decl := if name.startsWith "_root_." then (name.drop 7).toString.toName else ns ++ name.toName
      if before.env.contains decl then throw <| IO.userError s!"Target already present: {decl}"
      let some (.thmInfo thm) := state.commandState.env.toKernelEnv.find? decl
        | throw <| IO.userError s!"No source theorem {decl} at line {line}"
      for ty in types do
        unless ty == thm.type do throw <| IO.userError s!"Candidate type mismatch at {line}"
      next := next + 1
    if next < goals.size && line > goals[next]!.start then
      throw <| IO.userError s!"Did not find expected command at {goals[next]!.start}, reached {line}"
    if done then break
  unless next == goals.size do throw <| IO.userError s!"Missing goals after {next}"

end ProofBenchmark
