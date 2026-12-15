/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.RelativeIdentification

/-!
# Prediction and goals in archive coordinates

A reader wants a physical outcome described using an earlier archive.
The outcome is scored from outside. The score is not another observation
available to the reader.
-/

@[expose] public section

namespace Rati.Physics.Relative

variable {A L S R : Type}

namespace World

variable (W : World A L S)

/-- All attainable interpretations of a score after seeing y. The other
world can always be presented in sensor coordinates. -/
theorem result_iff {y : L} (seen : W.data.Seen y) (score : L → R) (r : R) :
    (∃ V : World A L L, V.data = W.data ∧ score (V.translate y) = r) ↔
    ∃ x, W.data.first x = W.live y ∧ score x = r := by
  constructor
  · rintro ⟨V, same, eq⟩
    have fits : W.data.Fits V.translate := same ▸ V.fits
    exact ⟨_, (W.fits_iff _).mp fits _ seen, eq⟩
  · rintro ⟨x, row, eq⟩
    obtain ⟨p, hp, px⟩ := (W.entry_iff seen x).mpr row
    obtain ⟨V, same, dict⟩ := (realization_iff _ _).mpr hp
    exact ⟨V, same, by rw [dict, px, eq]⟩

/-- Certainty of the score requires agreement across exactly the archive
labels with the observed response row. -/
theorem certain_iff {y : L} (seen : W.data.Seen y) (score : L → R) :
    (∀ V : World A L L, V.data = W.data → score (V.translate y) = score (W.translate y)) ↔
    ∀ x, W.data.first x = W.live y → score x = score (W.translate y) := by
  constructor
  · intro h x row
    obtain ⟨V, same, eq⟩ := (W.result_iff seen score (score x)).mpr ⟨x, row, rfl⟩
    exact eq.symm.trans (h V same)
  · intro h V same
    obtain ⟨x, row, eq⟩ := (W.result_iff seen score (score (V.translate y))).mp ⟨V, same, rfl⟩
    exact eq.symm.trans (h x row)

end World

namespace Restore

/-- Every command overwrites the state with the requested bit. The sensor
echoes it perfectly. The archive could have either polarity. -/
def direct : World Bool Bool Bool :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ a => a⟩

def reversed : World Bool Bool Bool :=
  ⟨Equiv.swap false true, Equiv.refl _, fun _ a => a⟩

theorem same : direct.data = reversed.data := rfl

/-- A plan can run arbitrary finite probes before choosing the final
command. For these overwrite devices the final command is itself the
resulting physical state. The goal is to restore the starting state. -/
def restores (W : World Bool Bool Bool) (x : Bool) (plan : World.Policy Bool Bool Bool) : Prop :=
  W.play (W.memory.symm x) plan = W.memory.symm x

theorem opposite (x : Bool) (plan : World.Policy Bool Bool Bool) :
    restores direct x plan ↔ ¬ restores reversed x plan := by
  have eq := direct.play_eq same x plan
  unfold restores
  rw [eq]
  generalize reversed.play _ plan = b
  cases x <;> cases b <;> decide

end Restore

end Rati.Physics.Relative
