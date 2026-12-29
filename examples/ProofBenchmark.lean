import examples.ProofBenchCore

/-! Entry point for the five-method A2 benchmark in `proof_benchmark.py`. -/

open Lean

unsafe def main (args : List String) : IO Unit := do
  let [path, mod, manifest, repeats] := args
    | throw <| IO.userError "Use python3 examples/proof_benchmark.py"
  let goals ← IO.ofExcept (Json.parse (← IO.FS.readFile manifest) >>= fromJson?)
  ProofBenchmark.replay path mod.toName goals repeats.toNat!
