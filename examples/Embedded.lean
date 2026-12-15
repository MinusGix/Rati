import Rati.Physics.SelfLocation

/-! Run with `lake env lean examples/Embedded.lean` after `lake build Rati.Physics`. -/

open Rati.Physics.Embedded Rati.Physics.SelfLocation

-- Both installations receive exactly the same initial input. Only one receives
-- a changed bit after sending a pulse. Show the register, signal and output.
def trace (z linked : Bool) (d : Prize) :=
  let s := Socket.ready z d linked
  (List.range 2).map fun t =>
    (localState socket reasoner s t, output socket reasoner s t)

#eval trace true false 3
#eval trace true true 3
#guard output socket reasoner (.ready true 3 false) 0 = Command.probe
#guard output socket reasoner (.ready true 3 false) 1 = Command.report false
#guard output socket reasoner (.ready true 3 true) 1 = Command.report true
#guard output socket reasoner (.ready false 2 true) 0 = Command.report false

-- Same return signal and register. Which locations could have produced them?
#eval possible selective 1 4 ((), .echo true)
#eval possible alwaysProbe 1 4 ((), .echo true)
#guard possible selective 1 4 ((), .echo true) == [true]
#guard possible alwaysProbe 1 4 ((), .echo true) == [false, true]

-- Hold the baseline fixed and vary the link. A covered sensor makes the two
-- locations indistinguishable even though the actual payments can differ.
#guard localState covered reasoner (.ready false 4 false) 1 =
  localState covered reasoner (.ready false 4 true) 1
#guard payout (atTime covered reasoner (.ready false 4 false) 2).plant = 4
#guard payout (atTime covered reasoner (.ready false 4 true) 2).plant = 0

-- Each row gives the late prize, then the totals for an immediate guess,
-- selective probing, probing both baselines without memory, and one bit.
def scores (d : Prize) :=
  (d.val, total immediate 1 d, total selective 2 d, total alwaysProbe 2 d, total reasoner 2 d)

#eval ([0, 1, 2, 3, 4] : List Prize).map scores
#guard scores 3 = (3, 8, 10, 6, 12)
#guard scores 4 = (4, 8, 12, 8, 16)
#guard total reasoner 1 4 = 0
#guard total compiled 2 4 = 16
