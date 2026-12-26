/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySplitRow
import Rati.Condensation.ParityCollisionJoint
import Rati.Condensation.ParityPriceExchange

/-!
# Regret from a nonrectangular or mixed priority table

The bound is uniform in the report and label alphabets. Each term on
the left vanishes at priority. Vanishing of all three terms will also
identify the equality cases.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

open Priority
variable [Finite S] (h : High n) (hx : Near n T.E.size) (hy : Near n T.E.swap.size)
    (m : T.E.mass ≤ 1 / 12)
include h hx hy m

theorem joint_near :
    joint n.p (2*T.E.size) (2*T.E.swap.size) +
      0.02*T.E.stray + 0.45*T.E.erasure + 0.5*T.missed ≤
      information n + T.law.given T.s Prod.fst + T.law.given T.s Prod.snd - T.law.H T.s := by
  have b : T.E.size + T.E.swap.size ≤ 0.04 := by linarith only [hx.small h,hy.small h]
  have d := RareEvent.erasure_price (c := 0.45) b (by norm_num) (by norm_num)
  have a := T.rare_charge (K := 3) (D := 0.5) (by linarith only [m])
    (by norm_num) (by linarith only [h.bound])
  linarith only [a,T.E.silence_penalty h (by linarith only [b]),
    mul_le_mul_of_nonneg_right d T.E.erasure_nonneg]

theorem pin_regret (order : T.charged ≤ T.swap.charged) :
    pinScore n + T.E.error/100 + T.missed/8 +
        pinMass n * (T.variation + T.swap.variation + T.twice)/16 ≤ Axis.cost n T.x T.y T.s := by
  have r := T.swap.split_singleton h hx hy
  rw [T.swap_given] at r
  rw [T.E.error_split]
  exact priced_regret h hx hy T.charged_nonneg T.twice_nonneg T.missed_nonneg
    T.variation_nonneg T.swap.variation_nonneg T.E.stray_nonneg T.E.erasure_nonneg
    T.E.hiddenMass_nonneg T.E.swap.hiddenMass_nonneg T.E.hidden_total T.total (T.balance order)
    (T.split_singleton h hy hx) r (T.joint_near h hx hy m)

private theorem pin_ordered (order : T.charged ≤ T.swap.charged) :
    pinScore n ≤ Axis.cost n T.x T.y T.s := by
  have v := mul_nonneg h.pinMass_pos.le
    (add_nonneg (add_nonneg T.variation_nonneg T.swap.variation_nonneg) T.twice_nonneg)
  linarith only [T.pin_regret h hx hy m order,T.E.error_nonneg,T.missed_nonneg,v]

theorem pin_lower : pinScore n ≤ Axis.cost n T.x T.y T.s := by
  rcases le_total T.charged T.swap.charged with le|le
  · exact T.pin_ordered h hx hy m le
  rw [← T.swap_cost]
  exact T.swap.pin_ordered h hy hx (T.E.mass_swap.trans_le m) le

end Labeling
end Rati.Condensation.NoisyParity.Masks.Weak
