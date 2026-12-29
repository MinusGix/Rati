import examples.PurchaseCore

/-! Run the four fixed plans and up to three block-level purchase policies. -/

open Lean Elab ProofBenchmark PurchasePolicy

namespace PurchaseBenchmark

def controls := #["direct", "pass", "buy", "rescue"]
def live := #["portfolio", "binary", "gate"]

/-- At most one decision per arm per block. The gate sees the first
failure of its own unassisted search before deciding on retries. -/
def step (s : Command.State) (offer : Input) (proof : String) (models : Array Model)
    (account : Account) (q : Input) (arm rep pos index : Nat) :
    IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let mut a := account
  let mut fee := 0
  let mut leaf : Option Nat := none
  let mut setup := 0
  if index == 1 && (arm == 4 || arm == 5) then
    let tick ← IO.getNumHeartbeats
    let (action, i) := choose models[arm - 4]! offer.header q.header 1 index
    a := {a with action}
    leaf := some i
    fee := (← IO.getNumHeartbeats) - tick
  if index == 1 && a.action == 2 then
    let (paid, charge) ← acquire s a offer.header proof
    a := paid
    setup := charge
  let base := if a.action == 2 then a.paid.getD s else s
  let primary ← trial base q.header a.action
  let mut retry : Option Trial := none
  if primary.ty.isNone then
    if a.waiting then
      let tick ← IO.getNumHeartbeats
      let (action, i) := choose models[2]! offer.header q.header 1 index
      a := {a with action, waiting := false}
      leaf := some i
      fee := (← IO.getNumHeartbeats) - tick
    if a.action == 3 then
      if a.paid.isNone then
        let (paid, charge) ← acquire s a offer.header proof
        a := paid
        setup := charge
      let some extended := a.paid | throw <| IO.userError "Unpaid retry"
      retry := some (← trial extended q.header 4)
  let ty := primary.ty.or (retry.bind (·.ty))
  let work := (← IO.getNumHeartbeats) - start
  let second ← retry.mapM (receipt s)
  let observation := leaf.map fun _ => observe 2 offer.header q.header 1 index
  SourceReuse.emit [("index", toJson index), ("arm", toJson arm), ("rep", toJson rep),
    ("position", toJson pos), ("action", toJson a.action), ("leaf", toJson leaf),
    ("paid", toJson a.paid.isSome), ("fee", toJson fee), ("setup", toJson setup),
    ("work", toJson work), ("primary", ← receipt s primary), ("retry", toJson second),
    ("observation", toJson observation)]
  return (a, ty)

unsafe def run (dir mod path : String) (line : Nat) : IO Unit := do
  let models : Array Model ← readJson (dir ++ "/models.json")
  if !models.isEmpty then
    if models.size != 3 then throw <| IO.userError "Expected three policies"
    check models[0]! #[0, 1, 2, 3]
    check models[1]! #[1, 2]
    check models[2]! #[1, 3]

  replayProgram dir mod path line {
    width := controls.size + models.size
    init := fun arm => {action := if arm < 4 then arm else 1, waiting := arm == 6}
    step := fun s offer proof => step s offer proof models
  }

end PurchaseBenchmark

unsafe def main (args : List String) : IO Unit := do
  let [dir, mod, path, line] := args | throw <| IO.userError "Use purchase_experiment.py"
  PurchaseBenchmark.run dir mod path line.toNat!
