import examples.SourceReuseCore

/-!
Post-hoc matched control for the extra `simp_all` attempt. All three
alternatives get the same unfolding rule. Disable its inverse locally
where unfolding `toIcoMod` caused a recursion failure.
-/

open Lean Elab ProofBenchmark

namespace ReuseControl

def actions := #["unfold", "free", "helper"]

def sample (key : Name) (base paid : Command.State) (g : Goal)
    (rep pos cap : Nat) : IO (Option Expr) := do
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  let arm := actions[(g.offset + rep + pos) % actions.size]!
  let start := if arm == "helper" then paid else base
  unless (start.env.toKernelEnv.find? key).isSome do throw <| IO.userError "Missing definition"
  let mut proof := " by first"
  if arm == "helper" then
    unless (start.env.toKernelEnv.find? SourceReuse.helper).isSome do
      throw <| IO.userError "Missing helper"
    proof := proof ++ " | (solve | simp_all [ratiSourceHelper])"
  if arm == "free" then proof := proof ++ " | (solve | simp_all)"
  let disable := if key == `toIcoMod then ", -self_sub_toIcoDiv_zsmul" else ""
  proof := proof ++ s!" | (solve | simp_all [{key}{disable}]) | rfl | (solve | simp) | grind"
  let s ← runOne start ("theorem _root_.ratiSourceTarget" ++ g.header ++ " :=" ++ proof) cap
  let ty := match s.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if s.messages.hasErrors || t.value.hasSorry || t.type.hasSorry then none else some t.type
    | _ => none
  let work := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  let msgs ← errors s.messages
  let status := classify msgs ty.isSome
  unless status == "accepted" || status == "failure" do
    throw <| IO.userError s!"Unexpected control result at {g.line} {arm}: {msgs}"
  let used := ty.isSome && SourceReuse.usesHelper
    start.env.toKernelEnv s.env.toKernelEnv SourceReuse.target
  if used && arm != "helper" then throw <| IO.userError "Unpurchased dependency"
  let bill : SourceReuse.Bill := ⟨status, work, time, used, ((msgs.headD "").take 100).toString⟩
  SourceReuse.emit [("phase", toJson "trial"), ("line", toJson g.line),
    ("repeat", toJson rep), ("position", toJson pos), ("arm", toJson arm),
    ("bill", toJson bill), ("observation", Json.null)]
  return ty

end ReuseControl

unsafe def main (args : List String) : IO Unit := do
  let [path, manifest] := args | throw <| IO.userError "Use reuse_control.py"
  let p : SourceReuse.Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  let some key := p.unfoldKey | throw <| IO.userError "Missing key"
  let saved ← IO.mkRef (#[] : Array (Array Expr))
  replay path p.source.toName p.goals p.repeats fun s g _ first => do
    if first then saved.set (← SourceReuse.runBlock s p ReuseControl.actions.size
      (ReuseControl.sample key.toName))
    return (← saved.get)[g.offset]!
