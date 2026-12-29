import examples.ResidualGate
import examples.SourceReuseCore

/-!
Use `residual_benchmark.py`. Measure both native references, matched forced
decisions, and (only after freezing the trees) in-command policies.
A block also includes the two native routes which never buy the helper.
-/

open Lean Elab ProofBenchmark StopBenchmark

namespace Residual

structure Arm where
  name : String
  tree : Tree
  deriving FromJson, Inhabited

structure Config where
  plan : SourceReuse.Plan
  arms : Array Arm
  deriving FromJson

structure Harness where
  input : IO.Ref Request
  output : IO.Ref (Option Observation)
  arms : Array Arm
  key : Option Name

def script (s : Command.State) (arm : String) (key : Option Name) : IO String := do
  let direct := " by " ++ methods[4]!.2
  if arm == "direct" then return direct
  if let some k := key then
    match arm with
    | "unbought" => return ← SourceReuse.combinedScript s "unfold_direct" k
    | "short" => return ← SourceReuse.combinedScript s "purchase_then_unfold_only" k
    | "full" => return ← SourceReuse.combinedScript s "purchase_then_unfold" k
    | _ =>
      for n in [SourceReuse.helper, k] do
        unless (s.env.toKernelEnv.find? n).isSome do throw <| IO.userError "Missing rule"
      return " by first | (solve | simp_all [ratiSourceHelper]) | ratiInspectResidual"
  match arm with
  | "short" => return " by first | rfl | simp"
  | "full" => return direct
  | _ => return " by first | rfl | ratiInspectResidual"

structure Trial where
  proof? : Option Expr
  bill : SourceReuse.Bill
  observation : Option Observation

/-- Meter the entire theorem command. A dependency walk and formatting
diagnostics afterwards are audits, as in SourceReuse.check. -/
def attempt (h : Harness) (base paid : Command.State) (header : String)
    (arm : Arm) (cap : Nat) : IO Trial := do
  h.output.set none
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  let bought := h.key.isSome && arm.name != "direct" && arm.name != "unbought"
  let start := if bought then paid else base
  if !arm.tree.isEmpty then
    h.input.set ⟨h.key, arm.tree, ["observe", "decline", "rich"].contains arm.name,
      if arm.name == "statement" then some header else none⟩
  let proof ← script start arm.name h.key
  let s ← runOne start ("theorem _root_.ratiSourceTarget" ++ header ++ " :=" ++ proof) cap
  let ty := match s.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if s.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  let cost := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  let obs ← h.output.get
  let errs ← errors s.messages
  let halted := obs.any (!·.go)
  if halted != (errs.any (·.contains stopped)) then
    throw <| IO.userError s!"Lost stop signal on {header}: {errs}"
  let expected (msg : String) := msg.contains "`simp_all` made no progress" ||
    msg.contains "simp_all made no progress" || msg.contains stopped
  -- A nested simp recursion limit can abort the whole command before
  -- the decision. It is not an ordinary miss. Charge and flag it separately.
  let depth := match errs with
    | [msg] => obs.isNone && ty.isNone && msg.startsWith
        "Tactic `simp` failed with a nested error:\nmaximum recursion depth has been reached"
    | _ => false
  let status := if depth then "depth" else if !errs.isEmpty && errs.all expected then "failure"
    else classify errs ty.isSome
  if status == "infrastructure" || (status == "capped" && cap != 1) then
    throw <| IO.userError s!"Invalid {arm.name} attempt on {header}: {errs}"
  let used := ty.isSome && SourceReuse.usesHelper
    start.env.toKernelEnv s.env.toKernelEnv SourceReuse.target
  if used && !bought then throw <| IO.userError "Unpurchased dependency"
  let bill := ⟨status, cost, time, used, ((errs.headD "").take 140).toString⟩
  return ⟨ty, bill, obs⟩

def controls (h : Harness) (s : Command.State) : IO Unit := do
  let ordinary := { h with key := none }
  let passive : Arm := ⟨"observe", #[#[0, 0, 1, 1]]⟩
  let stop : Arm := ⟨"selective", #[#[0, 0, 0, 0]]⟩
  let cases := #[
    (" : (1 : Nat) = 1", passive, true, none),
    (" (n : Nat) : 0 + n = n", stop, true, none),
    (" : False", passive, false, some false),
    (" (n : Nat) : n + 1 = 1 + n", passive, true, some false),
    (" (n : Nat) : (0 + n) + 1 = 1 + n", passive, true, some true),
    (" (n : Nat) : (0 + n) + 1 = 1 + n", stop, false, some true)]
  for (header, arm, accept, progress) in cases do
    let out ← attempt ordinary s s header arm 200000
    unless out.proof?.isSome == accept && out.observation.map (·.features[1]! == 1) == progress do
      throw <| IO.userError s!"Control failed {header}: {out.bill.diagnostic}"
    if let some obs := out.observation then
      unless obs.go == (arm.name == "observe") &&
          obs.features.size == (if obs.go then 22 else cheapSize) do
        throw <| IO.userError "Control failed to charge the selected observation"
  let capped ← attempt ordinary s s " : (1 : Nat) = 1" ⟨"full", #[]⟩ 1
  unless capped.bill.status == "capped" do throw <| IO.userError "Cap control failed"
  SourceReuse.emit [("phase", toJson "controls"), ("passed", toJson (cases.size + 1))]

def sample (h : Harness) (base paid : Command.State) (g : Goal)
    (rep pos cap : Nat) : IO (Option Expr) := do
  let arm := h.arms[(g.offset + rep + pos) % h.arms.size]!
  let t ← attempt h base paid g.header arm cap
  SourceReuse.emit [("phase", toJson "trial"), ("line", toJson g.line),
    ("repeat", toJson rep), ("position", toJson pos), ("arm", toJson arm.name),
    ("bill", toJson t.bill), ("observation", toJson t.observation)]
  return t.proof?

end Residual

open Residual in
unsafe def main (args : List String) : IO Unit := do
  let [path, manifest] := args | throw <| IO.userError "Use residual_benchmark.py"
  let cfg : Config ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  let p := cfg.plan
  if cfg.arms.size != p.repeats || cfg.arms.isEmpty then throw <| IO.userError "Unbalanced arms"
  for arm in cfg.arms do
    unless arm.tree.isEmpty do validateTree arm.tree
  let h : Harness := ⟨← IO.mkRef ⟨none, #[], false, none⟩, ← IO.mkRef none, cfg.arms,
    p.unfoldKey.map String.toName⟩
  register h.input h.output
  let saved ← IO.mkRef (#[] : Array (Array Expr))
  replay path p.source.toName p.goals p.repeats fun s g rounds first => do
    if s.env.contains SourceReuse.target || s.env.contains SourceReuse.helper then
      throw <| IO.userError "Name clash"
    if first then controls h s
    if h.key.isSome then
      if first then saved.set (← SourceReuse.runBlock s p h.arms.size (sample h))
      return (← saved.get)[g.offset]!
    let mut proofs := #[]
    for rep in [:rounds] do
      for pos in [:h.arms.size] do
        if let some ty ← sample h s s g rep pos p.cap then proofs := proofs.push ty
    return proofs
