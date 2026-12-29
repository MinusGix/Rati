import Rati.Bridge.InspectionChannel
import Lean

/-!
# One paid bit before committing to the whole file

Fix the cheap signal. A dual witness for each orientation of the bit bounds
its gain over the best uninformed choice under every prior. If the sharp
bound is positive, an explicit pair of files attains it. The two constant
decoders never benefit from paying for the bit.
-/

open Lean Rati.Bridge.InspectionValue

namespace InspectionPair

structure Ratio where
  num : Nat
  den : Nat
  deriving FromJson, Inhabited

def Ratio.read (q : Ratio) : IO ℚ := do
  if q.den == 0 then throw <| IO.userError "Invalid denominator"
  return (q.num : ℚ) / q.den

structure Offer where
  signal : Nat
  gain : Int
  inspection : Nat
  yes : Bool
  deriving FromJson, Inhabited

structure Witness where
  pos : Nat
  neg : Nat
  buy_on : Bool
  positive_mass : Ratio
  noise_below : Ratio
  deriving FromJson

structure Cell where
  signal : Nat
  offers : Array Offer
  opposed : Nat
  separated : Nat
  affordable : Nat
  best : Ratio
  witness : Option Witness
  coins : Array Ratio
  deriving FromJson

def verify (cell : Cell) : IO Unit := do
  let offers := cell.offers
  unless !offers.isEmpty && cell.signal < 16 && offers.all (·.signal == cell.signal) &&
      cell.coins.size == 2 do throw <| IO.userError "Invalid observation class"
  let d ← cell.best.read
  let g := fun i : Fin offers.size => (offers[i.val]!.gain : ℚ)
  let c := fun i : Fin offers.size => (offers[i.val]!.inspection : ℚ) + d
  for bit in [false, true] do
    let p ← cell.coins[bit.toNat]!.read
    let q := fun i : Fin offers.size => if offers[i.val]!.yes == bit then (1 : ℚ) else 0
    unless 0 ≤ p && p ≤ 1 do throw <| IO.userError "Bad purchase probability"
    for i in [:offers.size] do
      if h : i < offers.size then
        let k := (⟨i, h⟩ : Fin offers.size)
        unless gain g c q k ≤ p * g k do throw <| IO.userError "Invalid pointwise bound"
  let mut opposite := 0
  let mut split := 0
  let mut profitable := 0
  for x in offers do
    if x.gain ≤ 0 then continue
    for y in offers do
      if y.gain ≥ 0 then continue
      opposite := opposite + 1
      if x.yes == y.yes then continue
      split := split + 1
      if (x.inspection : ℚ) / x.gain + (y.inspection : ℚ) / (-y.gain) < 1 then
        profitable := profitable + 1
  unless (cell.opposed, cell.separated, cell.affordable) == (opposite, split, profitable) do
    throw <| IO.userError "Mismatched opposing-pair counts"
  if let some w := cell.witness then
    let some x := offers[w.pos]? | throw <| IO.userError "Missing gain"
    let some y := offers[w.neg]? | throw <| IO.userError "Missing loss"
    let t ← w.positive_mass.read
    let noise ← w.noise_below.read
    let v : ℚ := x.gain
    let u : ℚ := -y.gain
    unless x.yes == w.buy_on && y.yes != w.buy_on && 0 < v && 0 < u && 0 < d &&
        0 < t && t < 1 && 0 < noise && noise ≤ 1/2 do
      throw <| IO.userError "Invalid pair or prior"
    unless t*v == (1-t)*u && t*(v-x.inspection) - (1-t)*y.inspection == d &&
        d == noise * (t*v + (1-t)*u) do throw <| IO.userError "Incorrect gain or error threshold"
  else if d != 0 || profitable != 0 then
    throw <| IO.userError "Missing advantageous prior"

end InspectionPair

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Expected opposed.json"
  let cells : Array InspectionPair.Cell ← IO.ofExcept
    (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  if cells.isEmpty then throw <| IO.userError "No inspection signals"
  for c in cells do InspectionPair.verify c
  IO.println s!"Checked two orientations and optimal information value for {cells.size} cells"
