import examples.ProofBenchCore

/-!
# Source replay for module-private declarations and proofs inside types

This follows the original replay loop, with two extra checks needed by
the later continuation panels. The earlier training experiment pins
ProofBenchCore.lean byte for byte. Keep its measurement path intact.
-/

open Lean Elab

namespace ProofBenchmark

/-- Recheck the candidate itself against the exact advertised declaration type,
without bringing the source theorem or any of its proof into the candidate's
kernel environment. Only a generated proof in the statement may be renamed. -/
private def recheckHeaderProof (candidateEnv sourceEnv : Environment) (receipt : Expr)
    (target : Name) : IO Unit := do
  let aux := candidate ++ `_proof_1
  let aux' := target ++ `_proof_1
  let proj := candidate ++ `checkedAtSourceType
  if candidateEnv.contains target || candidateEnv.contains aux' || candidateEnv.contains proj then
    throw <| IO.userError "Fresh declaration expected"
  let some (.thmInfo t) := candidateEnv.toKernelEnv.find? candidate
    | throw <| IO.userError "Missing candidate"
  let some (.thmInfo a) := candidateEnv.toKernelEnv.find? aux
    | throw <| IO.userError "Missing generated candidate proof"
  let some (.thmInfo t') := sourceEnv.toKernelEnv.find? target
    | throw <| IO.userError "Missing source declaration"
  let some (.thmInfo a') := sourceEnv.toKernelEnv.find? aux'
    | throw <| IO.userError "Missing generated statement proof"
  let renamed := t.type.replace fun e => match e with
    | .const n ls => if n == aux then some (.const aux' ls) else none
    | _ => none
  unless receipt == t.type && renamed == t'.type && t.levelParams == t'.levelParams do
    throw <| IO.userError "Mismatch beyond the generated statement proof"
  unless a.type == a'.type && a.value == a'.value && a.levelParams == a'.levelParams do
    throw <| IO.userError "Different generated proofs"
  if a.type.hasSorry || a.value.hasSorry || t.type.hasSorry || t.value.hasSorry then
    throw <| IO.userError "Incomplete candidate or statement proof"
  let .ok env := candidateEnv.addDeclCore 200000000 4000
      (.thmDecl {a with name := aux'}) none true
    | throw <| IO.userError "Kernel rejected statement proof"
  let .ok env := env.addDeclCore 200000000 4000
      (.thmDecl {t with name := proj, type := t'.type}) none true
    | throw <| IO.userError "Kernel rejected candidate at the exact source type"
  let some (.thmInfo checked) := env.toKernelEnv.find? proj
    | throw <| IO.userError "Missing kernel recheck"
  unless checked.type == t'.type && checked.value == t.value && !env.contains target do
    throw <| IO.userError "Failed strict receipt check"
  IO.println s!"Rechecked at exact type: {target}"

/-- A successful command can optionally retain its own environment so
that the kernel can check it again if the header generated a local proof. -/
structure Receipt where
  type : Expr
  env? : Option Environment := none

/-- Process the original commands in order, dispatching a measurement immediately
before a selected declaration. The proof and target name never enter runOne.
The unsafe initializer hook loads Lean syntax and tactics from the pinned imports.
It does not change kernel checking. -/
unsafe def replayChecked (path : String) (mod : Name) (goals : Array Goal) (rounds : Nat)
    (asyncSource : Bool)
    (sample : Command.State → Goal → Nat → Bool → IO (Array Receipt)) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path
  let (header, ps, log) ← Parser.parseHeader ctx
  -- Some module-private names need the usual frontend declaration tasks.
  -- Drain them before exposing the next snapshot. runOne stays synchronous.
  let opts := Elab.async.set {} asyncSource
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
    if asyncSource then
      for task in after.commandState.snapshotTasks do
        for node in task.get.getAll do
          if node.diagnostics.msgLog.hasErrors || node.isFatal then
            throw <| IO.userError s!"Source task at line {line}: {← errors node.diagnostics.msgLog}"
      state := {after with commandState := {after.commandState with snapshotTasks := #[]}}
    else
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
      for receipt in types do
        unless receipt.type == thm.type do
          let some candidateEnv := receipt.env?
            | throw <| IO.userError s!"Candidate type mismatch at {line}"
          recheckHeaderProof candidateEnv state.commandState.env receipt.type decl
      next := next + 1
    if next < goals.size && line > goals[next]!.start then
      throw <| IO.userError s!"Did not find expected command at {goals[next]!.start}, reached {line}"
    if done then break
  unless next == goals.size do throw <| IO.userError s!"Missing goals after {next}"

end ProofBenchmark
