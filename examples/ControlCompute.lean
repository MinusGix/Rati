/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlCompute
import Rati.Physics.ControlTranslations

/-!
# Inferring components with no specified sites

Both devices are blind and use four states. One applies arbitrary toggles.
The other can independently write or preserve the bits.
-/

namespace Rati.Physics.Embedded.Examples

open Translations

-- Six ordered nontrivial splits and the two trivial splits.
#guard (plant.decompositions (false, false)).card == 8
#guard !plant.hasCommon (true, false)
#guard (plant.factorOps (false, false)).card == 1

def writer : Plant Bits Unit (Option Bool × Option Bool) :=
  ⟨fun _ => (), fun s a => (a.1.getD s.1, a.2.getD s.2)⟩

-- The two elementary replacements on the writer take one bit apiece.
#guard writer.hasCommon (false, false)
#guard let ops := writer.factorOps (true, true)
  ops.card == 2 && ops.image (fun op => op (true, true) (false, false)) ==
    {(true, false), (false, true)}

end Rati.Physics.Embedded.Examples
