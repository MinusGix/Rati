import examples.BoundPurchase

/-!
# Isolate naming a purchased rule from retaining a paid command state

Use the locked account and proof code directly. Open Pass and All once
per rotation. Blinded is a second view of the very same All account. Keep
its full setup charge, declarations, scope, hints, and audit names. Empty
only the array that supplies fresh names to the simplifier. This also
removes the small cost of checking membership in a nonempty array.

The script runs via `bound_mechanism.py`. The guarded evaluator avoids
redefining the entry point imported from BoundPurchase.
-/

open Lean Elab ProofBenchmark MinedBounds BoundPurchase

namespace BoundMechanism

structure Config where
  mod : String
  line : Nat
  last : Nat
  reverse : Bool
  deriving FromJson

def stream (s : Command.State) (path : String) (reverse : Bool) (r : Session)
    (next : IO.Ref Candidate) : IO (Array Expr) := do
  if s.env.contains SourceReuse.target || s.env.contains `ratiSourcePredicate then
    throw <| IO.userError "Name clash"
  let cs := discover s.env.toKernelEnv
  let audit := ((← BoundRetrieval.find s cs).filterMap id).toList.eraseDups.toArray
  let mut accounts := #[]
  for rep in [:3] do
    let first := (rep + reverse.toNat) % 2
    let a ← openAccount next s none first rep 0 ""
    let b ← openAccount next s none (1-first) rep 1 ""
    let (base, paid) := if first == 0 then (a, b) else (b, a)
    let hidden := {paid with kit := {paid.kit with helpers := #[]}}
    accounts := accounts.push #[(base, audit), (paid, audit), (hidden, paid.kit.helpers ++ audit)]
  let mut types := #[]
  let input ← IO.FS.Handle.mk path .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let q : Request ← IO.ofExcept (Json.parse line >>= fromJson?)
    let index := types.size + 1
    let mut receipts := #[]
    for rep in [:3] do
      for pos in [:3] do
        let arm := (index + rep + (if reverse then 2-pos else pos)) % 3
        let some (a, names) := accounts[rep]?.bind (·[arm]?) | throw <| IO.userError "Missing account"
        let (_, ty) ← step next r a names q arm index rep pos
        if let some t := ty then receipts := receipts.push t
    let sig ← SourceReuse.statement s q.predicate cap
    unless receipts.all (· == sig) do throw <| IO.userError s!"Wrong goal at {index}"
    types := types.push sig
  return types

unsafe def run (dir : String) : IO Unit := do
  let cfg : Config ← IO.ofExcept
    (Json.parse (← IO.FS.readFile (dir ++ "/config.json")) >>= fromJson?)
  let r ← session
  let next ← IO.mkRef (default : Candidate)
  register next
  let store ← IO.mkRef (#[] : Array Expr)
  let marker (n : Nat) : Goal := ⟨n, n, " : True", "ratiMarker", 0⟩
  let names := dir ++ "/names.json"
  replay (dir ++ "/prefix.lean") cfg.mod.toName #[marker cfg.line] 1 fun s _ _ _ => do
    store.set (← stream s (dir ++ "/requests.jsonl") cfg.reverse r next)
    let keys : Array String ← IO.ofExcept (Json.parse (← IO.FS.readFile names) >>= fromJson?)
    if keys.any (s.env.contains ·.toName) then throw <| IO.userError "Target already available"
    return #[]
  let types ← store.get
  let keys : Array String ← IO.ofExcept (Json.parse (← IO.FS.readFile names) >>= fromJson?)
  unless keys.size == types.size && !types.isEmpty do throw <| IO.userError "Wrong key count"
  replay (dir ++ "/check.lean") cfg.mod.toName #[marker cfg.last] 1 fun s _ _ _ => do
    for k in keys, ty in types do
      let some (.thmInfo thm) := s.env.toKernelEnv.find? k.toName
        | throw <| IO.userError s!"Missing original {k}"
      unless thm.type == ty do throw <| IO.userError s!"Wrong original {k}"
    return #[]
  SourceReuse.emit [("phase", toJson "checked"), ("names", toJson keys)]

unsafe def dispatch : IO Unit := do
  if let some dir ← IO.getEnv "RATI_BOUND_MECHANISM_DIR" then run dir

#eval dispatch

end BoundMechanism
