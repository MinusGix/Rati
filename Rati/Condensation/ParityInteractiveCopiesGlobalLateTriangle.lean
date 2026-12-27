/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateConversations

/-!
# The gain from a disagreement flag as prior uncertainty varies
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData)

/-- Two slopes contributed by the uncontaminated law. -/
def rise := (1-l.n.p)*l.s/2
def fall := l.n.p*l.t/2

def onset := l.rise/(l.rise+l.t*l.t)
def crest := (l.rise+l.fall)/(l.rise+l.fall+l.t*l.t)
def width := l.middle-l.low

theorem rise_pos : 0 < l.rise := by
  have : 0 < 1-l.n.p := by linarith only [l.n.small]
  have := l.qpos
  have := l.tpos
  rw [rise,l.s_eq]
  positivity

theorem fall_pos : 0 < l.fall := half_pos (mul_pos l.n.pos l.tpos)
theorem width_pos : 0 < l.width := sub_pos.mpr l.low_lt

theorem width_eq : l.width = l.q^2/(l.t*(1+l.t*l.t)) := by
  have := l.tpos
  rw [width,eq_div_iff (by positivity : l.t*(1+l.t*l.t) ≠ 0)]
  have d := l.left_slack
  rw [eq_div_iff (by positivity : 1+l.t*l.t ≠ 0)] at d
  rw [← mul_assoc,sub_mul,mul_comm l.middle,l.middle_eq,mul_comm l.low]
  exact d

theorem up : 0 < l.rise+l.t*l.t := add_pos l.rise_pos (mul_pos l.tpos l.tpos)
theorem down : 0 < l.rise+l.fall+l.t*l.t :=
  add_pos (add_pos l.rise_pos l.fall_pos) (mul_pos l.tpos l.tpos)

theorem thresholds : 0 < l.onset ∧ l.onset < l.crest ∧ l.crest < 1 := by
  have s := mul_pos l.tpos l.tpos
  refine ⟨div_pos l.rise_pos l.up,?_,(div_lt_one l.down).mpr (lt_add_of_pos_right _ s)⟩
  rw [onset,crest,div_lt_div_iff₀ l.up l.down]
  linarith only [mul_pos l.fall_pos s]

theorem onset_eq : l.onset * (l.rise+l.t*l.t) = l.rise := div_mul_cancel₀ _ l.up.ne'
theorem crest_eq : l.crest * (l.rise+l.fall+l.t*l.t) = l.rise+l.fall :=
  div_mul_cancel₀ _ l.down.ne'

theorem rising : -l.tilt = (l.c-l.onset)*(l.rise+l.t*l.t) := by
  rw [sub_mul,l.onset_eq]
  unfold tilt a rise s
  ring

theorem falling : l.t*l.b = (1-l.c)*l.fall := by unfold b fall; ring

theorem cross :
    -l.tilt - l.t*l.b = (l.c-l.crest)*(l.rise+l.fall+l.t*l.t) := by
  rw [l.rising,l.falling,sub_mul _ l.crest,l.crest_eq,sub_mul _ l.onset,l.onset_eq]
  ring

/-- All late replies tie up to and including the onset. They
tie again under completely arbitrary priors. -/
theorem prefer_iff : l.loss true < l.loss false ↔ l.onset < l.c ∧ l.c < 1 := by
  rw [l.prefer,← neg_pos,l.rising,mul_pos_iff_of_pos_right l.up,sub_pos]

theorem tie_iff : l.loss true = l.loss false ↔ l.c ≤ l.onset ∨ l.c = 1 := by
  rw [le_antisymm_iff,and_iff_right l.never_worse,← not_lt,l.prefer_iff,not_and_or,not_lt,not_lt]
  exact or_congr Iff.rfl ⟨fun h => le_antisymm l.range.2 h,fun h => h.ge⟩

/-- The advantage is the smaller of a rising and a falling line,
truncated below at zero. -/
theorem triangle :
    l.loss false - l.loss true =
      l.width * min ((1-l.c)*l.fall) (max 0 ((l.c-l.onset)*(l.rise+l.t*l.t))) := by
  rw [l.savings,← l.rising,← l.falling]
  rfl

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
