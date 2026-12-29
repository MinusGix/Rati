import examples.StopTree
import examples.ProofBenchCore

/-!
A3. A decision after a cheap failed proof search. Both staged methods run a fresh
theorem command for the continuation on exactly the original state. The fused
reference keeps Lean's native tactic backtracking. All work in the three actions,
including failed attempts, contributes to the total cost.
-/

open Lean Elab ProofBenchmark

namespace StopBenchmark

-- Return the features and selected action before reading the decision timer,
-- including when the tree is a single leaf.
@[noinline] def choose (tree : Tree) (header : String) (hb : Nat) : IO (Array Nat × Bool) := do
  let xs := extract header hb
  return (xs, decideTree tree xs)

structure Step where
  proof? : Option Expr
  log : MessageLog

def Step.status (step : Step) : IO String := do
  let msgs ← errors step.log
  let status := classify msgs step.proof?.isSome
  if status == "infrastructure" then
    throw <| IO.userError s!"Unexpected search error: {(msgs.headD "").take 500}"
  return status

/-- Ordinary kernel receipt, including the type for post-run source comparison. -/
def checked (s : Command.State) (header tactic : String) (cap : Nat) : IO Step := do
  let r ← runOne s ("theorem _root_.ratiA2Candidate" ++ header ++ " := by " ++ tactic) cap
  let proof? := match r.env.toKernelEnv.find? candidate with
    | some (.thmInfo thm) =>
      if !r.messages.hasErrors && !thm.value.hasSorry && !thm.type.hasSorry
      then some thm.type else none
    | _ => none
  return ⟨proof?, r.messages⟩

structure Result where
  method : String
  first : Step
  next? : Option Step := none
  features : Array Nat := #[]
  prefixHb : Nat := 0
  decisionHb : Nat := 0
  grindHb : Nat := 0
  exhausted : Bool := false

def actions : Array String := #["fused", "always", "policy"]

def runAction (s : Command.State) (header : String) (tree : Tree)
    (index cap beginHb : Nat) : IO Result := do
  let method := actions[index]!
  if method == "fused" then
    let first ← checked s header (methods[4]!.2) cap
    return {method, first}
  let first ← checked s header "first | rfl | simp" cap
  let afterFirst ← IO.getNumHeartbeats
  let prefixHb := afterFirst - beginHb
  if first.proof?.isSome then return {method, first, prefixHb}
  if prefixHb ≥ cap * 1000 then return {method, first, prefixHb, exhausted := true}
  let (features, proceed) ← if method == "policy" then choose tree header prefixHb
    else pure (#[], true)
  let afterChoice ← IO.getNumHeartbeats
  let decisionHb := if method == "policy" then afterChoice - afterFirst else 0
  let result : Result := {method, first, prefixHb, decisionHb, features}
  if !proceed then return result
  -- Lean uses 0 for unbounded computation. Do not start a second command
  -- if less than one whole configured heartbeat remains.
  let remaining := cap - (afterChoice - beginHb + 999) / 1000
  if remaining == 0 then return {result with exhausted := true}
  let next ← checked s header "grind" remaining
  let grindHb := (← IO.getNumHeartbeats) - afterChoice
  return {result with next? := some next, grindHb}

def attempt (s : Command.State) (line : Nat) (header : String) (tree : Tree)
    (offset rep pos cap : Nat) : IO (Option Expr) := do
  let beginNs ← IO.monoNanosNow
  let beginHb ← IO.getNumHeartbeats
  let r ← runAction s header tree ((offset + rep + pos) % actions.size) cap beginHb
  let hb := (← IO.getNumHeartbeats) - beginHb
  let ns := (← IO.monoNanosNow) - beginNs
  -- Inspect failure diagnostics outside the timed region. They never reach the tree.
  let first ← r.first.status
  let staged := r.method != "fused"
  let raw ← match r.next? with
    | some next => next.status
    | none => pure first
  let status := if first == "capped" || r.exhausted || hb > cap * 1000 then "capped"
    else if staged && first == "failure" && r.next?.isNone then "stopped"
    else raw
  IO.println <| "A3 " ++ (Json.mkObj [
    ("line", toJson line), ("method", toJson r.method), ("repeat", toJson rep),
    ("position", toJson pos), ("status", toJson status), ("cap", toJson cap),
    ("heartbeats", toJson hb), ("wall_ns", toJson ns),
    ("prefix_status", toJson (if staged then first else "none")),
    ("prefix_hb", toJson r.prefixHb), ("decision_hb", toJson r.decisionHb),
    ("grind_hb", toJson r.grindHb), ("continued", toJson r.next?.isSome),
    ("features", toJson r.features)]).compress
  return (r.next?.getD r.first).proof?

/-- For statement-only trees we can decide which script to try first.
Every goal pays for the decision, even a cheap prefix success. A positive
decision permits grind, but need not actually invoke it. -/
def single (s : Command.State) (line : Nat) (header : String) (tree : Tree)
    (offset rep pos cap : Nat) : IO (Option Expr) := do
  let beginNs ← IO.monoNanosNow
  let beginHb ← IO.getNumHeartbeats
  let method := #["fused", "prefix", "single"][(offset + rep + pos) % 3]!
  let (features, allow) ← if method == "single" then choose tree header 0
    else pure (#[], method == "fused")
  let elapsed := (← IO.getNumHeartbeats) - beginHb
  let tactic := if allow then methods[4]!.2 else "first | rfl | simp"
  let step ← checked s header tactic cap
  let hb := (← IO.getNumHeartbeats) - beginHb
  let ns := (← IO.monoNanosNow) - beginNs
  let raw ← step.status
  let status := if hb > cap * 1000 then "capped" else raw
  IO.println <| "A3 " ++ (Json.mkObj [
    ("line", toJson line), ("method", toJson method), ("repeat", toJson rep),
    ("position", toJson pos), ("status", toJson status), ("cap", toJson cap),
    ("heartbeats", toJson hb), ("wall_ns", toJson ns),
    ("decision_hb", toJson (if method == "single" then elapsed else 0)),
    ("allowed", toJson allow), ("features", toJson features)]).compress
  return step.proof?

def measure (singleCommand : Bool) (s : Command.State) (goal : Goal) (tree : Tree) (rounds : Nat)
    (first : Bool) : IO (Array Expr) := do
  if s.env.contains candidate then throw <| IO.userError "Candidate escaped rollback"
  let trial := if singleCommand then single else attempt
  let mut proofs := #[]
  for rep in [:rounds] do
    if first then
      for pos in [:actions.size] do
        let _ ← trial s 0 " : (1 : Nat) = 1" tree goal.offset rep pos 200000
        let _ ← trial s 1 " : False" tree goal.offset rep pos 200000
        let _ ← trial s 2 " : (1 : Nat) = 1" tree goal.offset rep pos 1
        let _ ← trial s 3 " (n : Nat) : n + 1 = 1 + n" tree goal.offset rep pos 200000
        -- Force both outcomes of an internal branch on the two controls.
        let ctrl := #[#[6, 0, 1, 2], #[0, 0, 0, 0], #[0, 0, 1, 1]]
        let _ ← trial s 4 " : False" ctrl goal.offset rep pos 200000
        let _ ← trial s 5 " (n : Nat) : n + 1 = 1 + n" ctrl goal.offset rep pos 200000
    for pos in [:actions.size] do
      if let some ty ← trial s goal.line goal.header tree goal.offset rep pos 200000 then
        proofs := proofs.push ty
  return proofs

end StopBenchmark

unsafe def main (args : List String) : IO Unit := do
  let singleCommand := args.head? == some "--single"
  let [path, mod, manifest, policy, repeats] := if singleCommand then args.drop 1 else args
    | throw <| IO.userError "Use python3 examples/stop_benchmark.py"
  let goals ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  let tree ← IO.ofExcept (Json.parse (← IO.FS.readFile policy) >>= fromJson?)
  StopBenchmark.validateTree tree
  if singleCommand && tree.any (fun row => row[0]! == 21) then
    throw <| IO.userError "Cannot observe prefix time before the search"
  ProofBenchmark.replay path mod.toName goals repeats.toNat!
    (fun s g => StopBenchmark.measure singleCommand s g tree)
