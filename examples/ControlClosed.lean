/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlClosedCompute
import examples.ControlProbes

/-!
# From a closed step table to a decomposition

All checks below run on the step table. The tests for a specified split
require neither knowing which memory split to try nor supplying an
observation interface. The searches start without named sites.
-/

namespace Rati.Physics.Embedded.ProbeExamples

open Latch

-- The proposed split works for whole histories in both systems.
#guard keep.checkHistory pair Set.univ
#guard copy.checkHistory pair Set.univ
-- Exposing every local transition distinguishes them.
#guard keep.checkProbe pair
#guard !copy.checkProbe pair

/-- One command bit activates each site permanently. -/
def switches : ClosedSystem Bits Bits :=
  ⟨fun z => (z.1, (z.1.1 || z.2.1, z.1.2 || z.2.2))⟩

#guard switches.probeTest.compatible (false, false)
#guard let ops := switches.probeTest.factors (false, false)
  ops.card == 2 && ops.image (fun op => op (true, true) (false, false)) ==
    {(true, false), (false, true)}
#guard ((switches.historyTest Set.univ).factors (true, false)).card == 2

/-- One command bit toggles each site on every tick. -/
def toggles : ClosedSystem Bits Bits :=
  ⟨fun z => (z.1, (z.1.1 ^^ z.2.1, z.1.2 ^^ z.2.2))⟩

#guard !toggles.probeTest.compatible (true, false)
#guard (toggles.probeTest.splits (false, false)).card == 8
#guard (toggles.probeTest.factors (true, true)).card == 1

end Rati.Physics.Embedded.ProbeExamples
