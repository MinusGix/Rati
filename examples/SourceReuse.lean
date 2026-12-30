import examples.SourceReuseCore

open Lean Elab ProofBenchmark

unsafe def main (args : List String) : IO Unit := do
  let path :: manifest :: flags := args | throw <| IO.userError "Use source_reuse.py"
  unless flags == [] || flags == ["--combined"] do throw <| IO.userError "Invalid mode"
  let plan : SourceReuse.Plan ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  let saved ← IO.mkRef (#[] : Array (Array Expr))
  replay path plan.source.toName plan.goals plan.repeats fun s g _ first => do
    if first then saved.set (← SourceReuse.block s plan (!flags.isEmpty))
    return (← saved.get)[g.offset]!
