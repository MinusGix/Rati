import Rati.Physics

/-! Run from the project root with `lake env lean examples/Physics.lean`.
The guards check the executable implementations independently of the displayed results. -/

open Rati.Physics

-- At Z = false, passive observation cannot locate the source of Y.
#eval [false, true].map ((Wires.signal false).run false)
#eval [false, true].map ((Wires.signal false).run true)
#guard [false, true].map ((Wires.signal false).run true) == [false, true]

-- The same local signal, scored once per site or twice for red.
#eval Forecast.fit (Wires.weights 1 1) Wires.target ((Wires.signal false).run false) false
#eval Forecast.fit (Wires.weights 2 1) Wires.target ((Wires.signal false).run false) false
#guard Forecast.fit (Wires.weights 2 1) Wires.target ((Wires.signal false).run false) false = 2/3

-- A negative answer at every queried deadline means the arrival was at least 4.
#eval [0, 1, 3, 4, 5, 100].map fun a => Delay.pulse.conduct a (Delay.scan id 4)
#guard Delay.pulse.conduct 100 (Delay.scan id 4) == 4

-- Two founders, one responsive. A once-only subsidy costs five units.
-- Compare decisions at successive horizons, keeping the physical model fixed.
def subsidize (t : ℕ) := selectBest (Selection.net (fun _ => 1) t 5) false [true]
#eval (List.range 5).map subsidize
#guard (List.range 5).map subsidize == [false, false, false, true, true]

open Rati.Physics.Copies

-- Add source inspection to the menu, keeping the prior and deployment fixed.
#eval [plan 1 [guessDouble], plan 2 [guessDouble]]
#eval [plan 1 [guessDouble, inspect], plan 2 [guessDouble, inspect]]
#guard value 1 inspect = 1
#guard value 2 inspect = 7/5
