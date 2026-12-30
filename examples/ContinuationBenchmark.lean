import examples.ReplayChecked
import examples.SourceReuseCore
import examples.ResidualGate

/-!
Compare running `grind` on the original and the simplified goal. All four
routes have a single theorem command and share the same heartbeat cap.
-/

open Lean Elab Tactic ProofBenchmark

namespace ContinuationBenchmark

def routes := #[
  ("original", "first | rfl | (solve | simp) | grind"),
  ("rewritten", "first | rfl | ((try simp) <;> grind)"),
  ("rewrite_first", "first | rfl | (solve | (simp <;> grind)) | grind"),
  ("original_first", "first | rfl | (solve | simp) | grind | (simp <;> grind)")]

def measure (base : Command.State) (g : Goal) (cap : Nat) : IO (Array Receipt) := do
  if base.env.contains candidate then throw <| IO.userError "Candidate escaped rollback"
  let mut proofs := #[]
  for rep in [:routes.size] do
    for pos in [:routes.size] do
      let ns ← IO.monoNanosNow
      let hb ← IO.getNumHeartbeats
      let (arm, tac) := routes[(g.offset + rep + pos) % routes.size]!
      let s ← runOne base ("theorem _root_.ratiA2Candidate" ++ g.header ++ " := by " ++ tac) cap
      let ty := match s.env.toKernelEnv.find? candidate with
        | some (.thmInfo t) =>
          if s.messages.hasErrors || t.value.hasSorry || t.type.hasSorry then none else some t.type
        | _ => none
      let work := (← IO.getNumHeartbeats) - hb
      let time := (← IO.monoNanosNow) - ns
      let msgs ← errors s.messages
      let status := classify msgs ty.isSome
      if status == "infrastructure" then
        throw <| IO.userError s!"Unexpected result at {g.line} {arm}: {msgs}"
      let bill : SourceReuse.Bill := ⟨status, work, time, false, ((msgs.headD "").take 100).toString⟩
      SourceReuse.emit [("phase", toJson "trial"), ("arm", toJson arm),
        ("line", toJson g.line), ("repeat", toJson rep), ("position", toJson pos),
        ("bill", toJson bill)]
      if let some t := ty then proofs := proofs.push ⟨t, some s.env⟩
  return proofs

/-- Outside the meter for the two paired statements only. Print the
simplified target and re-run the actual feature extractor. -/
def readPair (log : IO.Ref (Option (String × Array Nat))) : Tactic := fun _ => do
  let [first] ← getUnsolvedGoals | throwError "Expected one residual"
  let obs ← Residual.inspect ⟨none, #[#[0,0,1,1]], true, none⟩ true first 1
  let printed ← first.withContext do pure (toString (← Meta.ppExpr (← first.getType)))
  log.set (some (printed, obs.features))

end ContinuationBenchmark

open ContinuationBenchmark in
unsafe def main (args : List String) : IO Unit := do
  let [path, manifest, mode] := args | throw <| IO.userError "Use continuation_benchmark.py"
  let p : SourceReuse.Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  let log ← IO.mkRef none
  if mode == "pair" then
    let k := `Lean.Parser.Tactic.ratiReadPair
    Parser.addBuiltinParser `tactic k true (Parser.node k (Parser.symbol "ratiReadPair")) 1024
    tacticElabAttribute.addBuiltin k `ContinuationBenchmark.readPair (readPair log)
  let saved ← IO.mkRef (#[] : Array (Array Receipt))
  replayChecked path p.source.toName p.goals p.repeats (mode == "tasks") fun s g _ first => do
    if mode != "pair" then return ← measure s g p.cap
    if first then
      for goal in p.goals do
        let types ← measure s goal p.cap
        -- The original theorem binds a section instance which an auxiliary
        -- definition of its predicate can omit. Require accepted kernel
        -- theorems for both statements and compare those exact types.
        if types.isEmpty then throw <| IO.userError "No kernel receipt for the matched pair"
        log.set none
        -- The observation survives tactic rollback in the IO reference.
        -- Close even when only the original goal admits a proof.
        let checked ← runOne s ("theorem _root_.ratiA2Candidate" ++ goal.header ++
          " := by first | (simp; ratiReadPair; grind) | grind") p.cap
        let some (.thmInfo t) := checked.env.toKernelEnv.find? candidate
          | throw <| IO.userError "Missing paired theorem"
        if checked.messages.hasErrors || t.value.hasSorry || t.type.hasSorry then
          throw <| IO.userError "Invalid paired theorem"
        let some (target, xs) ← log.get | throw <| IO.userError "Missing paired target"
        SourceReuse.emit [("phase", toJson "pair"), ("line", toJson goal.line),
          ("target", toJson target), ("features", toJson xs)]
        saved.modify (·.push (types.push ⟨t.type, none⟩))
    return (← saved.get)[g.offset]!
