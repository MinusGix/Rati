import examples.ReplayChecked
import examples.SourceReuseCore

/-!
# Pricing the direction of an existing rule

Every real goal is checked against its source declaration. Rephrasings
added at the selected snapshot are charged separately and checked against
their own quantified predicates. See `support_triggers.py`.
-/

open Lean Elab ProofBenchmark

namespace SupportTriggers

structure Action where
  label : String
  script : String
  deriving FromJson, Inhabited

structure Variant where
  label : String
  header : String
  predicate : String
  deriving FromJson

structure Plan where
  source : String
  goals : Array Goal
  cap : Nat
  actions : Array Action
  probe : Nat
  variants : Array Variant
  deriving FromJson

def measure (s : Command.State) (p : Plan) (header label : String) (offset : Nat) :
    IO (Array Receipt) := do
  if s.env.contains candidate then throw <| IO.userError "Candidate already in scope"
  let n := p.actions.size
  let mut receipts := #[]
  for rep in [:n] do
    for pos in [:n] do
      let start ← IO.getNumHeartbeats
      let a := p.actions[(offset + rep + pos) % n]!
      let c ← runOne s ("theorem _root_.ratiA2Candidate" ++ header ++ " := by " ++ a.script) p.cap
      let ty := match c.env.toKernelEnv.find? candidate with
        | some (.thmInfo t) =>
          if c.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
        | _ => none
      let work := (← IO.getNumHeartbeats) - start
      let msgs ← errors c.messages
      let status := classify msgs ty.isSome
      unless status == "accepted" || status == "failure" do
        throw <| IO.userError s!"Unexpected trial on {label}, {a.label}: {msgs}"
      if let some t := ty then receipts := receipts.push (⟨t, some c.env⟩ : Receipt)
      SourceReuse.emit [("goal", toJson label), ("arm", toJson a.label), ("status", toJson status),
        ("repeat", toJson rep), ("position", toJson pos), ("heartbeats", toJson work)]
  return receipts

end SupportTriggers

open SupportTriggers in
unsafe def main (args : List String) : IO Unit := do
  let [path, config] := args | throw <| IO.userError "Use support_triggers.py"
  let p : Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile config) >>= fromJson?)
  replayChecked path p.source.toName p.goals p.actions.size false fun s g _ _ => do
    let receipts ← measure s p g.header (toString g.line) g.offset
    if g.line == p.probe then
      for v in p.variants, j in [:p.variants.size] do
        let types ← measure s p v.header v.label (j+1)
        let expected ← SourceReuse.statement s v.predicate p.cap
        unless types.all (·.type == expected) do
          throw <| IO.userError s!"Variant type mismatch for {v.label}"
    return receipts
