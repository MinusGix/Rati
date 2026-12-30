import examples.SourceReuseCore

/-!
A controlled follow-up at `sup_le_iff`. Change the hints offered to `grind`
on one fixed statement. Then price using that proof over later declarations
on the very same pre-helper snapshot. No subsequent source proof is available.
-/

open Lean Elab ProofBenchmark

namespace JoinHints

def width := 8

def hints (mask : Nat) : List Name := Id.run do
  let mut names := #[]
  for n in #[`le_sup_left, `le_sup_right, `sup_le], i in [:3] do
    if mask.testBit i then names := names.push n
  return names.toList

def mention (env : Environment) (names : List Name) : IO String := do
  if names.isEmpty then return ""
  for n in names do
    unless (env.toKernelEnv.find? n).isSome do throw <| IO.userError s!"Missing {n}"
  return " [" ++ String.intercalate ", " (names.map toString) ++ "]"

/-- On the first goal, the mask selects the three individual hints.
On later goals, bits select the derived lemma, equality expansion and
the three original hints respectively. In the second panel always expand
and always offer the original hints to grind. Bits 1 and 2 now select
putting those hints in simp too and grinding on the rewritten state. -/
def trial (followup : Bool) (base paid : Command.State) (g : Goal) (rep pos cap : Nat) : IO (Option Expr) := do
  let ns ← IO.monoNanosNow
  let hb ← IO.getNumHeartbeats
  let mask := (g.offset + rep + pos) % width
  let probe := g.offset == 0
  let buy := !probe && mask.testBit 0
  let expand := !probe && (followup || mask.testBit 1)
  let keys := hints (if probe then mask else if followup || mask.testBit 2 then 7 else 0)
  let start := if buy then paid else base
  let mut proof := " by first | rfl | (solve | simp)"
  let fallback := "grind" ++ (← mention start.env keys)
  if buy || expand then
    let names := (if buy then [SourceReuse.helper] else []) ++
      (if expand then [`le_antisymm_iff] else []) ++
      (if followup && mask.testBit 1 then keys else [])
    let simpTac := "simp" ++ (← mention start.env names)
    let extra := if followup && mask.testBit 2 then
        "(" ++ simpTac ++ " <;> " ++ fallback ++ ")"
      else simpTac
    proof := proof ++ " | (solve | " ++ extra ++ ")"
  proof := proof ++ " | " ++ fallback
  let s ← runOne start ("theorem _root_.ratiSourceTarget" ++ g.header ++ " :=" ++ proof) cap
  let ty := match s.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if s.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  let work := (← IO.getNumHeartbeats) - hb
  let time := (← IO.monoNanosNow) - ns
  let msgs ← errors s.messages
  let status := classify msgs ty.isSome
  unless status == "accepted" || status == "failure" do
    throw <| IO.userError s!"Invalid trial at {g.line} mask {mask}: {msgs}"
  let used := ty.isSome && SourceReuse.usesHelper
    start.env.toKernelEnv s.env.toKernelEnv SourceReuse.target
  if used && !buy then throw <| IO.userError "Unexpected dependency"
  let bill : SourceReuse.Bill := ⟨status, work, time, used, ((msgs.headD "").take 100).toString⟩
  SourceReuse.emit [("phase", toJson (if probe then "subset" else "later")),
    ("line", toJson g.line), ("repeat", toJson rep), ("position", toJson pos),
    ("mask", toJson mask), ("bill", toJson bill)]
  return ty

def measure (followup : Bool) (s : Command.State) (p : SourceReuse.Plan) : IO (Array (Array Expr)) := do
  let script := " by first | rfl | (solve | simp) | grind" ++ (← mention s.env (hints 7))
  unless p.suppliedProof == script && p.repeats == width do throw <| IO.userError "Bad join plan"
  let mut probes := #[]
  for rep in [:width] do
    for pos in [:width] do
      if let some t ← trial followup s s p.goals[0]! rep pos p.cap then probes := probes.push t
  let saved ← SourceReuse.runBlock s p width (trial followup)
  return saved.set! 0 (saved[0]! ++ probes)

end JoinHints

unsafe def main (args : List String) : IO Unit := do
  let [path, manifest, panel] := args | throw <| IO.userError "Use join_hints.py"
  unless panel == "original" || panel == "followup" do throw <| IO.userError "Unknown panel"
  let p : SourceReuse.Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  let saved ← IO.mkRef (#[] : Array (Array Expr))
  replay path p.source.toName p.goals p.repeats fun s g _ first => do
    if first then saved.set (← JoinHints.measure (panel == "followup") s p)
    return (← saved.get)[g.offset]!
