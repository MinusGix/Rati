import examples.PurchaseCore

/-!
# A simplification step can disappear from the kernel proof

Replay the PMF.bind offer at its original boundary. Charge the same
commands as the block experiment for Direct, Pass, Buy and a paid
copy of Pass. The other arms try direct unfolding, later unfolding and three ways
of supplying a computation rule locally. Each has to reproduce
its instructions in every proof attempt. This is a diagnostic chosen
after inspecting a discrepancy in the screened sample.

Run through `acquisition_guide.py`. The kernel recheck and simplifier
explanation are outside the timed commands.
-/

open Lean Elab ProofBenchmark PurchaseBenchmark

namespace AcquisitionGuide

def routes := #["direct", "pass", "buy", "blind", "early", "late", "fresh", "separate", "scoped"]

def extra (i : Nat) : String :=
  match i with
  | 4 => "simp_all [PMF.bind]"
  | 5 => "simp_all <;> simp_all [PMF.bind]"
  | _ =>
    let types := if i == 6 then "{α β : Type*} " else
      if i == 7 then "{α : Type*} {β : Type*} " else ""
    let intro := if i == 8 then "" else "{_ _} "
    "simp_all [show ∀ " ++ types ++ "(p : PMF α) (f : α → PMF β) (b : β), " ++
      "p.bind f b = ∑' a, p a * f a b from fun " ++ intro ++ "_ _ _ => rfl]"

/-- Keep the same initial attempts, rollback and final fallback. -/
def search (s : Command.State) (q : Input) (i : Nat) : IO Trial := do
  if i < 4 then return ← trial s q.header (if i == 3 then 1 else i)
  let start ← IO.getNumHeartbeats
  let code := "first | rfl | (solve | simp) | (solve | " ++ extra i ++ ") | grind"
  let result ← runOne s ("theorem _root_.ratiSourceTarget" ++ q.header ++ " := by " ++ code) cap
  let ty := match result.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if result.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  return ⟨result, ty, (← IO.getNumHeartbeats) - start⟩

/-- Check the exact result of the paid route again, with only the
pre-purchase environment. Do not copy any declaration from setup. -/
def recheck (s paid : Command.State) (t : Trial) (q : Input) : IO Unit := do
  let name := SourceReuse.target
  unless !s.env.contains SourceReuse.helper && !s.env.contains name &&
      paid.env.contains SourceReuse.helper && t.ty.isSome do
    throw <| IO.userError "Expected a successful paid proof and a fresh prefix"
  let some (.thmInfo th) := t.state.env.toKernelEnv.find? name
    | throw <| IO.userError "Missing paid result"
  if th.type.hasSorry || th.value.hasSorry ||
      SourceReuse.usesHelper s.env.toKernelEnv t.state.env.toKernelEnv name then
    throw <| IO.userError "Not an independent proof term"
  let .ok checked := s.env.addDeclCore 200000000 4000 (.thmDecl th) none true
    | throw <| IO.userError s!"Recheck failed: {th.value.getUsedConstants.filter (!s.env.contains ·)}"
  let some (.thmInfo fresh) := checked.toKernelEnv.find? name
    | throw <| IO.userError "Missing rechecked theorem"
  unless !checked.contains SourceReuse.helper && fresh.type == th.type && fresh.value == th.value do
    throw <| IO.userError "Changed proof in fresh environment"
  -- Ask the simplifier which lemma set to replay, separately from the
  -- actual paid proof above. Do not infer term dependency from this list.
  let why ← runOne paid ("theorem _root_.ratiSourceTarget" ++ q.header ++
    " := by simp_all? [ratiSourceHelper]") cap
  let notes ← why.messages.toList.mapM fun msg => msg.data.toString
  let some (.thmInfo explained) := why.env.toKernelEnv.find? name
    | throw <| IO.userError "Simplifier explanation failed"
  unless !why.messages.hasErrors && explained.type == th.type &&
      notes.any (·.contains "ratiSourceHelper") do
    throw <| IO.userError s!"Missing rewrite advice: {notes}"
  SourceReuse.emit [("rechecked", toJson true), ("suggestion", toJson notes),
    ("proof", toJson (toString th.value))]

def step (reverse : Bool) (s : Command.State) (offer : Input) (proof : String)
    (initial : Account) (q : Input) (slot rep pos index : Nat) : IO (Account × Option Expr) := do
  let i := if reverse then routes.size - 1 - slot else slot
  let start ← IO.getNumHeartbeats
  let (a, setup) ← if index == 1 && (i == 2 || i == 3) then
    acquire s initial offer.header proof else pure (initial, 0)
  let current := a.paid.getD s
  let t ← search current q i
  let work := (← IO.getNumHeartbeats) - start
  if i == 2 && index == 2 && rep == 0 then
    recheck s current t q
  SourceReuse.emit [("route", toJson routes[i]!), ("index", toJson index),
    ("rep", toJson rep), ("position", toJson pos), ("paid", toJson a.paid.isSome),
    ("setup", toJson setup), ("work", toJson work), ("primary", ← receipt s t)]
  return (a, t.ty)

end AcquisitionGuide

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line, order] := args
    | throw <| IO.userError "Use acquisition_guide.py"
  unless mod == "Mathlib.Probability.ProbabilityMassFunction.Monad" && line == "111" &&
      (order == "forward" || order == "reverse") do
    throw <| IO.userError "Expected the original PMF.bind offer"
  replayProgram dir mod path line.toNat! {
    width := AcquisitionGuide.routes.size
    init := fun _ => { action := 0 }
    step := AcquisitionGuide.step (order == "reverse")
  }
