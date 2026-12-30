/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveProgram
import Rati.LogicalInduction.UniversalGroupConstant

/-!
# Recovering safe targets that eventually stop moving

On shrinking signed boxes, a computable grouping of the permanent
support law handles all finite histories followed by a fixed quote.
The scan discards all early replies as soon as it reads a complete
round on the stationary tail.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

/-- The target may change arbitrarily for any finite number of days.
The programs are given no date at which changes cease. -/
def Stabilizing (W : WorldStream (ℕ → ℚ)) (ask publish : Code) : Prop :=
  ∀ P, IsLogicalInductorStream W eval Set.univ P →
    (∃ n p, ∀ i ≥ n, P i = p) →
    ∃ y Q, MovingReplies ask P y ∧ Quotes publish y Q ∧
      IsLogicalInductorStream W eval Set.univ Q ∧ Approaches W eval P Q

variable {ask publish : Code} {W : WorldStream (ℕ → ℚ)}

theorem Stabilizing.constants (ok : Stabilizing W ask publish) : SucceedsOn W ask publish :=
  fun p safe => ok (fun _ => p) safe ⟨0, p, fun _ _ => rfl⟩

/-- A finite change of inputs affects only finitely many published snapshots. -/
private theorem forget {P Q : Market ℕ ℚ} {block : ℕ → ℕ} {m : ℕ}
    (late : ∀ j, j < block j) (same : ∀ i ≥ m, P i = Q i) :
    Close W eval (decode block ((Refresh.coordinates ℚ).truthful P))
      (decode block ((Refresh.coordinates ℚ).truthful Q)) := by
  obtain ⟨n, hn⟩ := last_late m
  apply close_of_eventually_eq (m := n)
  intro i hi
  funext j
  simp only [decode, Function.comp_apply, snapshot]
  split
  · next on =>
    have after := (hn.trans (last_mono hi)).trans
      ((rounds.id_le _).trans (read_bounds ((late j).trans_le on)).1)
    simp only [clip, Probe.truthful_eq, Refresh.coordinates, Probe.questions, Probe.scan,
      same _ after]
  rfl

theorem stabilizing (boxes : Boxes W) (base : (persistent W).Nonempty)
    (group : EffectiveGrouping (persistent W)) : ∃ ask publish, Stabilizing W ask publish := by
  obtain ⟨block, ask, publish, _, _, late, impl, dec⟩ := group.scan base
  refine ⟨ask, publish, ?_⟩
  rintro P safe ⟨m, p, same⟩
  let y := (Refresh.coordinates ℚ).truthful P
  have before : Close W eval P (fun _ => p) := close_of_eventually_eq same
  have after := forget (W := W) (Q := fun _ => p) late same
  obtain ⟨output, near⟩ := boxes.decode_constants (persistent_nonempty.mp base) dec
    (before.safe_iff.mp safe) ((Refresh.valid ℚ).accepts _)
  refine ⟨y, _, ?_, impl.2 y, after.safe_iff.mpr output,
    before.approaches.trans (near.trans after.approaches.symm)⟩
  intro i
  obtain ⟨o, asks, test⟩ := impl.1 y i
  refine ⟨o, asks, ?_⟩
  rw [test]
  exact Probe.truthful_eq _ _ _

/-- With enumerable exclusions of permanent supports, the criterion
is identical for constant and eventually constant targets. -/
theorem stabilizing_iff (boxes : Boxes W) (enum : Exclusions (persistent W)) :
    (∃ ask publish, Stabilizing W ask publish) ↔
      (persistent W).Nonempty ∧ EffectiveGrouping (persistent W) := by
  refine ⟨?_, fun h => stabilizing boxes h.1 h.2⟩
  rintro ⟨ask, publish, ok⟩
  exact (succeedsOn_iff boxes enum).mp ⟨ask, publish, ok.constants⟩

end Rati.LogicalInduction.Universal.Groups.Program
