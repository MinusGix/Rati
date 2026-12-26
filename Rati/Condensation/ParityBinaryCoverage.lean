/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryChart16010956
import Rati.Condensation.ParityBinaryChart162
import Rati.Condensation.ParityBinaryChart1675
import Rati.Condensation.ParityBinaryChart190

/-!
# Combining the common binary location checks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Chart

theorem cover : Covered 0.16010956 0.3 :=
  cover16010956 |>.join cover162 |>.join cover165 |>.join cover1675
    |>.join cover170 |>.join cover175 |>.join cover180 |>.join cover190
    |>.join cover200 |>.join cover210 |>.join cover220 |>.join cover230
    |>.join cover240 |>.join cover250 |>.join cover260 |>.join cover270
    |>.join cover280 |>.join cover290

end Rati.Condensation.NoisyParity.Masks.Binary
