import examples.PurchaseCore

/-!
# Check presentation-sensitive offer choices

Replay only the original source prefix. Each presentation is a fresh,
kernel-checked predicate in the same state. Its quantified body must be
identical to the original offer type. No requests or proof trials are read.
-/

open Lean ProofBenchmark PurchaseBenchmark PurchasePolicy

namespace PurchasePresentation

structure Probe where
  source : String
  start : Nat
  models : Array Model
  binders : String
  beforeBody : String
  proposition : String
  afterBody : String
  deriving FromJson

unsafe def run (path config : String) : IO Unit := do
  let p : Probe ← readJson config
  if p.models.size != 3 || p.models.any (·.scope > 1) then
    throw <| IO.userError "Expected three offer-only models"
  check p.models[0]! #[0, 1, 2, 3]
  check p.models[1]! #[1, 2]
  check p.models[2]! #[1, 3]
  let marker : Goal := ⟨p.start, p.start, " : True", "ratiMarker", 0⟩
  let results ← IO.mkRef (#[] : Array Json)
  replay path p.source.toName #[marker] 1 fun s _ _ _ => do
    if s.env.contains `ratiSourcePredicate || s.env.contains SourceReuse.helper then
      throw <| IO.userError "Name clash"
    let mut original : Option Expr := none
    for body in #[p.proposition, "((" ++ p.proposition ++ "))", "(" ++ p.proposition ++ ")"] do
      let header := p.binders ++ ":" ++ p.beforeBody ++ body ++ p.afterBody
      let pred := p.binders ++ ":= (" ++ body ++ " : Prop)"
      let ty ← SourceReuse.statement s pred cap
      if let some first := original then
        if first != ty then throw <| IO.userError "Offer type changed"
      else
        original := some ty
      let choices := p.models.map fun m => choose m header "" 1 1
      results.modify (·.push <| Json.mkObj [("header", toJson header), ("predicate", toJson pred),
        ("choices", toJson choices)])
    return #[]
  SourceReuse.emit [("source", toJson p.source), ("start", toJson p.start),
    ("forms", toJson (← results.get))]

end PurchasePresentation

unsafe def main (args : List String) : IO Unit := do
  let [path, config] := args | throw <| IO.userError "Expected prefix and offer probe"
  PurchasePresentation.run path config
