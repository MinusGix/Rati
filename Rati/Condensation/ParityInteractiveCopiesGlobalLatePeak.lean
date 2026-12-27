/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateTriangle

/-!
# The unique prior contamination with the greatest advantage
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData)

def peak := l.width * ((1-l.crest)*l.fall)

theorem peak_pos : 0 < l.peak :=
  mul_pos l.width_pos (mul_pos (sub_pos.mpr l.thresholds.2.2) l.fall_pos)

theorem top :
    (1-l.crest)*l.fall = (l.crest-l.onset)*(l.rise+l.t*l.t) := by
  rw [sub_mul l.crest,l.onset_eq]
  linarith only [l.crest_eq]

theorem before_crest (h : l.c < l.crest) : l.loss false - l.loss true < l.peak := by
  rw [l.triangle,peak,l.top]
  refine mul_lt_mul_of_pos_left ((min_le_right _ _).trans_lt (max_lt ?_ ?_)) l.width_pos
  · exact mul_pos (sub_pos.mpr l.thresholds.2.1) l.up
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right h _) l.up

theorem after_crest (h : l.crest < l.c) : l.loss false - l.loss true < l.peak := by
  rw [l.triangle]
  exact mul_lt_mul_of_pos_left ((min_le_left _ _).trans_lt
    (mul_lt_mul_of_pos_right (sub_lt_sub_left h _) l.fall_pos)) l.width_pos

theorem at_crest (h : l.c = l.crest) : l.loss false - l.loss true = l.peak := by
  rw [l.triangle,h,l.top,min_eq_left (le_max_right _ _),peak,l.top]

theorem advantage_le : l.loss false - l.loss true ≤ l.peak := by
  rcases lt_trichotomy l.c l.crest with h|h|h
  · exact (l.before_crest h).le
  · exact (l.at_crest h).le
  exact (l.after_crest h).le

theorem advantage_eq : l.loss false - l.loss true = l.peak ↔ l.c = l.crest := by
  refine ⟨fun e => ?_,l.at_crest⟩
  exact le_antisymm (le_of_not_gt fun h => (l.after_crest h).ne e)
    (le_of_not_gt fun h => (l.before_crest h).ne e)

/-- Vary only the prior range, keeping the source fixed. -/
def advantageAt (c : Icc (0 : ℝ) 1) : ℝ :=
  let k : LawData := ⟨l.n,l.high,c.val,c.property⟩
  k.loss false - k.loss true

theorem greatest :
    IsGreatest (Set.range l.advantageAt) l.peak ∧
    ∀ c, l.advantageAt c = l.peak ↔ c.val = l.crest := by
  have f : ∀ c, l.advantageAt c = l.peak ↔ c.val = l.crest :=
    fun c => (LawData.mk l.n l.high c.val c.property).advantage_eq
  have r := l.thresholds
  refine ⟨⟨⟨⟨l.crest,⟨(r.1.trans r.2.1).le,r.2.2.le⟩⟩,(f _).mpr rfl⟩,?_⟩,f⟩
  rintro _ ⟨c,rfl⟩
  exact (LawData.mk l.n l.high c.val c.property).advantage_le

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
