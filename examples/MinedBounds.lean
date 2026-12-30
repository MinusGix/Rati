import examples.MinedBoundsCore

/-! Run the fixed single-operation block and check discovery in two other files. -/

open Lean Elab ProofBenchmark MinedBounds in
unsafe def main (args : List String) : IO Unit := do
  let prefixPath :: mod :: line :: extra := args | throw <| IO.userError "Use mined_bounds.py"
  let r ← runner
  let next ← IO.mkRef (default : Candidate)
  register next
  let kits ← build next prefixPath mod line.toNat!
  if extra.isEmpty then return

  -- Reveal a single anonymous request before opening the plan. In the
  -- generation-only controls this file is empty and no demand is simulated.
  let [source, manifest, request] := extra | throw <| IO.userError "Missing input"
  let demand ← IO.FS.readFile request
  let mut requested := #[]
  for (a, _) in kits, rep in [:kits.size] do
    if demand.isEmpty then break
    let paid ← prepare next a.state 200000 rep 0 true (some demand)
    let _ ← recordedTypes a paid
    requested := requested.push paid

  -- The complete source is used only for the final independent type check.
  let p : SourceReuse.Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  unless p.source == mod && p.goals[0]!.start == line.toNat! && p.repeats == kits.size &&
      p.suppliedProof.isEmpty && p.unfoldKey.isNone do throw <| IO.userError "Invalid plan"
  let some (first, paid) := kits[0]? | throw <| IO.userError "No kits"
  unless (if p.goals.size == 1 then demand.isEmpty else demand == p.predicates[1]!) do
    throw <| IO.userError "Wrong first request"
  let signature ← SourceReuse.statement first.state p.predicates[0]! p.cap
  let checked ← recordedTypes first paid
  let some i := checked.idxOf? signature | throw <| IO.userError "No matching bound theorem"
  SourceReuse.emit [("phase", toJson "match"), ("name", toJson paid.helpers[i]!.toString)]
  let mut types := #[#[checked[i]!]]
  for g in p.goals[1:] do
    let mut receipts := #[]
    for (a, b) in kits, rep in [:kits.size] do
      let some c := requested[rep]? | throw <| IO.userError "Missing deferred buyer"
      for pos in [:5] do
        let mask := (g.offset + rep + pos) % 5
        let buy := mask.testBit 0 || mask == 4
        let kit := if mask == 4 then c else if buy then b else a
        if let some ty ← later r kit g rep pos p.cap buy (mask ≥ 2) then
          receipts := receipts.push ty
    types := types.push (receipts.push (← SourceReuse.statement first.state
      p.predicates[g.offset]! p.cap))
  let results := types
  replay source mod.toName p.goals repeats fun _ g _ _ => pure results[g.offset]!
