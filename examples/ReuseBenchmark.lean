import examples.ProofBenchCore

/-!
C1. Counterfactual purchase of a single rewrite.

All paid setup declarations run before the target manifest is read. Each arm
starts from the same imported environment. The only persistent change allowed
in a block is to fill its empty slot once. A rewrite uses the slot's private
environment. Even an unused declaration can alter Lean's work on an unrelated
goal, so every fallback parses and checks a fresh declaration from the exact
same base state as the direct arm. Target declarations are always discarded.
-/

open Lean Elab

namespace ReuseBenchmark

structure Offer where
  degree : Nat
  query : String
  deriving FromJson, Inhabited

-- The Python evaluator keeps degree and perturbation labels out of this type.
structure Block where
  name : String
  queries : Array String
  deriving FromJson, Inhabited

structure Meter where
  status : String
  heartbeats : Nat
  wall_ns : Nat
  deriving ToJson, Inhabited

def skip : Meter := ⟨"skipped", 0, 0⟩

def start : IO (Nat × Nat) := do
  let ns ← IO.monoNanosNow
  return (← IO.getNumHeartbeats, ns)

def stop (clock : Nat × Nat) (status : String) : IO Meter := do
  let hb ← IO.getNumHeartbeats
  return ⟨status, hb - clock.1, (← IO.monoNanosNow) - clock.2⟩

structure Slot where
  state : Command.State
  degree : Nat

def arms := #["direct", "four", "five", "lazy"]
def cached := `ratiC1Cached
def target := `ratiC1Target
def cap := 200000

/-- Count only genuine theorem receipts. A rewrite success must actually
depend on the newly proved theorem. The direct route must not depend on it. -/
def receipt (s : Command.State) (name : Name) (mustUse : Bool) : IO (Option Expr) := do
  if s.messages.hasErrors then return none
  let some (.thmInfo thm) := s.env.toKernelEnv.find? name
    | throw <| IO.userError "Missing kernel receipt"
  if thm.type.hasSorry || thm.value.hasSorry then throw <| IO.userError "Placeholder"
  if (thm.value.find? (·.isConstOf cached)).isSome != mustUse then
    throw <| IO.userError "Wrong proof dependency"
  return some thm.type

def buy (base : Command.State) (offers : Array Offer) (degree : Nat) : IO (Slot × Meter) := do
  let clock ← start
  let some offer := offers.find? (·.degree == degree)
    | throw <| IO.userError "Unknown purchase"
  if base.env.contains cached then throw <| IO.userError "Slot already full"
  let script := "theorem ratiC1Cached" ++ offer.query ++ " := by ring_nf"
  let s ← ProofBenchmark.runOne base script cap
  unless (← receipt s cached false).isSome do
    throw <| IO.userError s!"Purchase failed: {← ProofBenchmark.errors s.messages}"
  let slot := Slot.mk s degree
  return (slot, ← stop clock "accepted")

def detect (q : String) : IO (Nat × Meter) := do
  let clock ← start
  let left := (q.splitOn " = ").head!
  let degree := if left.contains ") ^ 4" then 4 else if left.contains ") ^ 5" then 5 else 0
  return (degree, ← stop clock "checked")

def lookup (slot : Slot) (signal : Nat) : IO (Bool × Meter) := do
  let clock ← start
  let present := (slot.state.env.toKernelEnv.find? cached).isSome
  if present != (slot.degree != 0) then throw <| IO.userError "Invalid slot"
  let hit := present && slot.degree == signal
  return (hit, ← stop clock (if hit then "hit" else "miss"))

def attempt (s : Command.State) (query : String) (useCache : Bool) :
    IO (Option Expr × Meter) := do
  let clock ← start
  let tactic := if useCache then "rw [ratiC1Cached]" else "ring_nf"
  let script := "theorem ratiC1Target" ++ query ++ " := by " ++ tactic
  let result ← ProofBenchmark.runOne s script cap
  let proof ← receipt result target useCache
  let bill ← stop clock (if proof.isSome then "accepted" else "failure")
  if proof.isNone then
    let errs ← ProofBenchmark.errors result.messages
    if !useCache || ProofBenchmark.classify errs false != "failure" then
      throw <| IO.userError s!"Unexpected proof failure: {errs}"
  return (proof, bill)

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println ("C1 " ++ (Json.mkObj fields).compress)

def setup (base : Command.State) (offers : Array Offer) (rep pos : Nat) :
    IO Slot := do
  let arm := arms[(rep + pos) % arms.size]!
  let degree := if arm == "four" then 4 else if arm == "five" then 5 else 0
  let (slot, charge) ← if degree == 0 then pure (⟨base, 0⟩, Meter.mk "empty" 0 0)
    else buy base offers degree
  emit [("phase", toJson "setup"), ("arm", toJson arm), ("slot", toJson degree),
    ("repeat", toJson rep), ("position", toJson pos), ("status", toJson charge.status),
    ("heartbeats", toJson charge.heartbeats), ("wall_ns", toJson charge.wall_ns)]
  return slot

def measure (base : Command.State) (initial : Slot) (offers : Array Offer) (arm block q : String)
    (i rep pos : Nat) : IO (Slot × Expr) := do
  if initial.state.env.contains target then throw <| IO.userError "Earlier target leaked"
  let direct := arm == "direct"
  let (signal, scan) ← if direct then pure (0, skip) else detect q
  let (slot, setupFee) ← if arm == "lazy" && initial.degree == 0 && signal != 0 then
    buy initial.state offers signal else pure (initial, skip)
  let (hit, search) ← if direct then pure (false, skip) else lookup slot signal
  let (proof, rewriteFee) ← if hit then attempt slot.state q true else pure (none, skip)
  let (final, fallback) ← if proof.isSome then pure (proof, skip) else attempt base q false
  let some ty := final | throw <| IO.userError "No accepted proof"
  let charges := [scan, setupFee, search, rewriteFee, fallback]
  emit [("phase", toJson "goal"), ("arm", toJson arm), ("repeat", toJson rep),
    ("position", toJson pos), ("block", toJson block), ("index", toJson i),
    ("query", toJson q), ("signal", toJson signal), ("slot", toJson slot.degree),
    ("used", toJson proof.isSome), ("status", toJson "accepted"),
    ("detect", toJson scan), ("buy", toJson setupFee), ("lookup", toJson search),
    ("rewrite", toJson rewriteFee), ("fallback", toJson fallback),
    ("heartbeats", toJson (charges.map Meter.heartbeats).sum),
    ("wall_ns", toJson (charges.map Meter.wall_ns).sum)]
  return (slot, ty)

unsafe def run (offerFile blockFile : String) (rounds : Nat) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let ctx := Parser.mkInputContext "import Mathlib.Tactic.Ring\n" "<prefix>"
  let (header, _, log) ← Parser.parseHeader ctx
  let opts := Elab.async.set {} false
  let (env, log) ← processHeader header opts log ctx (trustLevel := 0) (mainModule := `C1)
  if log.hasErrors then throw <| IO.userError s!"Header: {← ProofBenchmark.errors log}"
  let base := Command.mkState env {} opts
  -- Warm the algebra tactic on an unrelated control. Discard this declaration.
  let _ ← attempt base " (x y : ℤ) : x * y = y * x" false
  let offers : Array Offer ← IO.ofExcept (Json.parse (← IO.FS.readFile offerFile) >>= fromJson?)
  let mut prepared := #[]
  for rep in [:rounds] do
    let mut slots := Array.replicate arms.size (Slot.mk base 0)
    for pos in [:arms.size] do
      let slot ← setup base offers rep pos
      slots := slots.set! ((rep + pos) % arms.size) slot
    prepared := prepared.push slots

  let blocks : Array Block ← IO.ofExcept (Json.parse (← IO.FS.readFile blockFile) >>= fromJson?)
  for rep in [:rounds] do
    for block in blocks do
      let mut slots := prepared[rep]!
      for i in [:block.queries.size] do
        let mut reference : Option Expr := none
        for pos in [:arms.size] do
          let j := (i + rep + pos) % arms.size
          let some current := slots[j]? | throw <| IO.userError "Missing slot"
          let (slot, ty) ← measure base current offers arms[j]! block.name block.queries[i]! i rep pos
          if let some prev := reference then
            unless prev == ty do throw <| IO.userError "Different theorem types"
          reference := some ty
          slots := slots.set! j slot

end ReuseBenchmark

unsafe def main (args : List String) : IO Unit := do
  let [offers, blocks, rounds] := args | throw <| IO.userError "Use reuse_benchmark.py"
  ReuseBenchmark.run offers blocks rounds.toNat!
