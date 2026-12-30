import examples.MinedBoundsCore

/-!
# Pay for a rule when its operation arrives

Each trial keeps one prefix and the rules it has paid for. Goal attempts
are read-only. All arms finish the current request before the driver reads
another line. Original theorem names and source arrive after the last trial.
See `mixed_demand.py` for the stream design and checks on every bill.
-/

open Lean Elab ProofBenchmark MinedBounds

namespace MixedDemand

def cap := 200000
def actions := #["pass", "all", "join", "meet", "pair", "first", "each", "after"]

structure Request where
  header : String
  predicate : String
  deriving FromJson

structure Account where
  candidates : Array Candidate
  kit : Library
  tried : Array Nat

/-- The two named operations supply strong fixed comparators. The three
online policies never receive these names. -/
def initial (action : String) (op : Name) : Bool :=
  action == "all" || ((action == "join" || action == "pair") && op == `Max.max) ||
    ((action == "meet" || action == "pair") && op == `Min.min)

def acquire (next : IO.Ref Candidate) (a : Account) (ids : Array Nat) : IO Account := do
  let mut kit := a.kit
  let mut tried := a.tried
  for i in ids do
    if tried.contains i then continue
    tried := tried.push i
    if let some state ← establish next kit.state a.candidates[i]! i cap then
      kit := { kit with state, helpers := kit.helpers.push (freshName i) }
  return {a with kit, tried}

def openAccount (next : IO.Ref Candidate) (s : Command.State) (action : String)
    (rep pos : Nat) : IO Account := do
  let start ← IO.getNumHeartbeats
  let cs := discover s.env.toKernelEnv
  let groups ← cs.mapM fun c => do
    let some p := BundleSearch.query c.statement | throw <| IO.userError "Invalid rule"
    pure (p.op, c.rules)
  let indexes := Array.range groups.size
  let kit := Library.mk s (cs.toList.flatMap (·.rules)) #[] groups
  let a ← acquire next ⟨cs, kit, #[]⟩ (indexes.filter fun i => initial action groups[i]!.1)
  let work := (← IO.getNumHeartbeats) - start
  SourceReuse.emit [("phase", toJson "open"), ("arm", toJson action), ("repeat", toJson rep),
    ("position", toJson pos), ("ops", toJson (groups.map (·.1.toString))),
    ("rules", toJson (groups.map fun g => g.2.map Name.toString)),
    ("tried", toJson a.tried), ("helpers", toJson (a.kit.helpers.map Name.toString)),
    ("heartbeats", toJson work)]
  let _ ← recordedTypes kit a.kit
  return a

/-- A first-use buyer must inspect a request *before* attempting its
proof. A trailing buyer uses the operation filter's existing observation
and may pay for a proof after a stream's last request. -/
def step (next : IO.Ref Candidate) (r : Runner) (a : Account) (action : String)
    (q : Request) (index rep pos : Nat) : IO (Account × Option Expr) := do
  let start ← IO.getNumHeartbeats
  let inspect := action == "first" && index == 0 ||
    action == "each" && a.tried.size < a.candidates.size
  let now ← if inspect then do
    let visible := (← SourceReuse.statement a.kit.state q.predicate cap).getUsedConstants
    let wanted := (Array.range a.kit.groups.size).filter fun i => visible.contains a.kit.groups[i]!.1
    acquire next a wanted
  else pure a
  let pre := (← IO.getNumHeartbeats) - start
  let g : Goal := ⟨index+1, index+1, q.header, "", index⟩
  let ty ← later r now.kit g rep pos cap (!now.kit.helpers.isEmpty) true
  let resume ← IO.getNumHeartbeats
  let result ← if action == "after" then do
    let some seen ← r.choices.get | throw <| IO.userError "Missing observation"
    acquire next now seen
  else pure now
  let post := (← IO.getNumHeartbeats) - resume
  SourceReuse.emit [("phase", toJson "step"), ("arm", toJson action), ("repeat", toJson rep),
    ("position", toJson pos), ("line", toJson (index+1)), ("inspect", toJson inspect),
    ("pre", toJson pre), ("post", toJson post), ("tried", toJson result.tried),
    ("helpers", toJson (result.kit.helpers.map Name.toString))]
  return (result, ty)

/-- The acquisition state for each arm and repeat is persistent. Only
proof receipts, including the type of every unsuccessful target, escape. -/
def stream (s : Command.State) (requests : String) (r : Runner) (next : IO.Ref Candidate)
    (rounds : Nat) : IO (Array Expr) := do
  if s.env.contains SourceReuse.target then throw <| IO.userError "Target name already in use"
  let width := actions.size
  let mut accounts := #[]
  for rep in [:rounds] do
    for pos in [:width] do
      let a ← openAccount next s actions[(pos+rep)%width]! rep pos
      accounts := accounts.push a
  let some first := accounts[0]? | throw <| IO.userError "Need at least one repetition"
  let kit := first.kit
  let mut types := #[]
  let input ← IO.FS.Handle.mk requests .read
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let q : Request ← IO.ofExcept (Json.parse line >>= fromJson?)
    let index := types.size
    let mut receipts := #[]
    for rep in [:rounds] do
      for pos in [:width] do
        let slot := (pos+index)%width
        let k := rep * width + slot
        let some a := accounts[k]? | throw <| IO.userError "Missing account"
        let action := actions[(slot+rep)%width]!
        let (a', ty) ← step next r a action q index rep pos
        if let some t := ty then receipts := receipts.push t
        if a'.tried.size != a.tried.size then
          let _ ← recordedTypes kit a'.kit
        accounts := accounts.set! k a'
    let sig ← SourceReuse.statement s q.predicate cap
    unless receipts.all (· == sig) do throw <| IO.userError s!"Wrong goal at {index}"
    types := types.push sig
  return types

/-- This marker is appended after the corresponding real source prefix.
The original file is only replayed after the measured requests. -/
unsafe def run (prefixPath mod requests source names : String) (line last rounds : Nat) : IO Unit := do
  let r ← runner
  let next ← IO.mkRef (default : Candidate)
  register next
  let store ← IO.mkRef (#[] : Array Expr)
  let marker (n : Nat) : Goal := ⟨n, n, " : True", "ratiMarker", 0⟩
  replay prefixPath mod.toName #[marker line] rounds fun s _ _ _ => do
    store.set (← stream s requests r next rounds)
    let keys : Array String ← IO.ofExcept (Json.parse (← IO.FS.readFile names) >>= fromJson?)
    if keys.any (s.env.contains ·.toName) then throw <| IO.userError "Target was already available"
    return #[]
  let types ← store.get
  let keys : Array String ← IO.ofExcept (Json.parse (← IO.FS.readFile names) >>= fromJson?)
  unless keys.size == types.size && !types.isEmpty do throw <| IO.userError "Wrong key count"
  replay source mod.toName #[marker last] rounds fun s _ _ _ => do
    for k in keys, ty in types do
      let some (.thmInfo thm) := s.env.toKernelEnv.find? k.toName
        | throw <| IO.userError s!"Missing original {k}"
      unless thm.type == ty do throw <| IO.userError s!"Wrong original {k}: {ty} vs {thm.type}"
    return #[]
  SourceReuse.emit [("phase", toJson "checked"), ("names", toJson keys)]

end MixedDemand

unsafe def main (args : List String) : IO Unit := do
  let [short, mod, requests, source, keys, line, last, n] := args
    | throw <| IO.userError "Use mixed_demand.py"
  MixedDemand.run short mod requests source keys line.toNat! last.toNat! n.toNat!
