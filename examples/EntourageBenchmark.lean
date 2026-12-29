import examples.AcquisitionSignal

/-!
# A definition in place of a purchased lemma

This diagnostic was selected after seeing the horizon results. The
definition and optional ball hint are supplied by hand. All proof scripts
start with the original direct attempts and end with the original fallback.
The only online policy is the earlier Sunk rule. A matched control replaces
each of its assisted calls by definition unfolding on the original prefix.

Run via `examples/entourage.py`. Only the offer, current request and
current account are available to the decision.
-/

open Lean Elab ProofBenchmark PurchaseBenchmark

namespace EntourageBenchmark

def routes := #["direct", "pass", "buy", "blind", "unfold", "plain", "ball", "sunk", "matched"]
def sunk := #[0, 3, 6, 7, 15]

/-- Use the same command cap and tactic ordering for each spelling. -/
def search (s : Command.State) (q : Input) (action : Nat) : IO Trial := do
  if action ≤ 2 then return ← trial s q.header action
  let start ← IO.getNumHeartbeats
  let attempt ← match action with
    | 3 => pure "simp_all [dynEntourage]"
    | 4 => pure "simp [dynEntourage]"
    | 5 => pure "simp_all [dynEntourage, SetRel.mem_ball]"
    | _ => throw <| IO.userError "Unknown proof action"
  let code := "first | rfl | (solve | simp) | (solve | " ++ attempt ++ ") | grind"
  let result ← runOne s ("theorem _root_.ratiSourceTarget" ++ q.header ++ " := by " ++ code) cap
  let ty := match result.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if result.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  return ⟨result, ty, (← IO.getNumHeartbeats) - start⟩

/-- Track constants in proof values through fresh auxiliary declarations.
Stop at a purchased helper or a prefix declaration. Occurrence alone need
not imply a particular simplification fired. This is outside the bill. -/
def references (s : Command.State) (t : Trial) : Array String := Id.run do
  if t.ty.isNone then return #[]
  let keys := #[SourceReuse.helper, `Dynamics.dynEntourage, `SetRel.mem_ball]
  let mut seen : NameSet := {}
  let mut pending := [SourceReuse.target]
  repeat
    let n :: rest := pending | break
    pending := rest
    if seen.contains n then continue
    seen := seen.insert n
    if n == SourceReuse.helper || s.env.contains n then continue
    let some decl := t.state.env.toKernelEnv.find? n | continue
    let some term := decl.value? (allowOpaque := true) | continue
    pending := term.getUsedConstants.toList ++ pending
  return (keys.filter seen.contains).map Name.toString

def step (reverse : Bool) (s : Command.State) (offer : Input) (proof : String)
    (initial : Account) (q : Input) (slot rep pos index : Nat) : IO (Account × Option Expr) := do
  let i := if reverse then routes.size - 1 - slot else slot
  if index == 1 && !(s.env.contains `Dynamics.dynEntourage && s.env.contains `SetRel.mem_ball) then
    throw <| IO.userError "Missing prefix hints"
  let start ← IO.getNumHeartbeats
  let mut action := #[0, 1, 2, 1, 3, 4, 5, 0, 0][i]!
  let mut label := none
  let mut fee := 0
  if i ≥ 7 then
    let tick ← IO.getNumHeartbeats
    let signal := ActivationBenchmark.signal 2 offer.header q.header index
    if sunk.contains signal then action := if i == 7 then 2 else 3
    label := some signal
    fee := (← IO.getNumHeartbeats) - tick
  let usePaid := action == 2 || i == 3
  let (now, setup) ← if usePaid && initial.paid.isNone then
    acquire s initial offer.header proof else pure (initial, 0)
  let base := if usePaid then now.paid.getD s else s
  let t ← search base q action
  let work := (← IO.getNumHeartbeats) - start
  SourceReuse.emit [("route", toJson routes[i]!), ("index", toJson index),
    ("rep", toJson rep), ("position", toJson pos), ("action", toJson action),
    ("label", toJson label), ("fee", toJson fee), ("setup", toJson setup),
    ("work", toJson work), ("paid", toJson now.paid.isSome), ("usePaid", toJson usePaid),
    ("references", toJson (references s t)), ("primary", ← receipt s t)]
  return (now, t.ty)

end EntourageBenchmark

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line, order] := args
    | throw <| IO.userError "Use entourage.py"
  unless mod == "Mathlib.Dynamics.TopologicalEntropy.DynamicalEntourage" && line == "55" &&
      (order == "forward" || order == "reverse") do
    throw <| IO.userError "Expected the dynamical entourage offer"
  replayProgram dir mod path line.toNat! {
    width := EntourageBenchmark.routes.size
    init := fun _ => {action := 0}
    step := EntourageBenchmark.step (order == "reverse")
  }
