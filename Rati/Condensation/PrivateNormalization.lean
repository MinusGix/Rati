/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PredictivePart

/-!
# Replacing the private slots while preserving every shared record
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {X Y : I → Type} {Z : Finset I → Type}
    (μ : Law E) {x : (i : I) → E → X i} {y : (i : I) → E → Y i}
    (a : (B : Finset I) → E → Z B)

/-- Suppress the private slots and keep all shared records. -/
def sharedOnly (B : Finset I) (w : E) : Option (Z B) :=
  if ∃ i, B = {i} then none else some (a B w)

omit [Fintype E] in
/-- Every shared record seen by reader i can also be read by the
*group* of remaining readers with all of their slots. -/
theorem shared_other (i : I) :
    Function.FactorsThrough (block (sharedOnly a) (cone {i}))
      (block a (touch (Finset.univ.erase i))) := by
  intro u v h
  apply (block_eq _).mpr
  intro B hb
  unfold sharedOnly
  split
  · rfl
  rename_i ne
  apply congrArg some
  refine (block_eq _).mp h B (mem_touch.mpr ?_)
  by_contra no
  apply ne
  refine ⟨i,Finset.Subset.antisymm (fun j hj => ?_) (mem_cone.mp hb)⟩
  apply Finset.mem_singleton.mpr
  by_contra diff
  exact no ⟨j,Finset.mem_erase.mpr ⟨diff,Finset.mem_univ _⟩,hj⟩

variable {a} (d : Decodes y a)
include d

omit [Fintype E] in
private theorem normalized_cone (B : Finset I) :
    Function.FactorsThrough (block (addPrivate y (sharedOnly a)) (cone B))
      (block a (cone B)) := by
  intro w v h
  apply (block_eq _).mpr
  intro C hc
  apply Prod.ext
  · change sharedOnly a C w = sharedOnly a C v
    simp [sharedOnly,(block_eq _).mp h C hc]
  funext j
  by_cases eq : C = {j}
  · subst C
    have inc : cone {j} ⊆ cone B := fun _ ht =>
      mem_cone.mpr ((mem_cone.mp hc).trans (mem_cone.mp ht))
    simp [addPrivate,d j (block_mono a inc h)]
  simp [addPrivate,eq]

/-- Normalize each singleton to its original report. The upper slots
are untouched up to renaming, so no group's score increases. -/
theorem normalized_score (A : Finset I) :
    μ.score (addPrivate y (sharedOnly a)) A ≤ μ.score a A := by
  apply Finset.sum_le_sum
  intro B hb
  have ne := (upper_touch A B hb).1
  apply sub_le_sub (μ.H_mono (normalized_cone d B))
  apply μ.H_mono
  intro u v h
  apply (block_eq _).mpr
  intro C hc
  have big : ¬ ∃ i, C = {i} := by
    rintro ⟨i,rfl⟩
    obtain ⟨diff,sub⟩ := Finset.mem_erase.mp hc
    exact diff (Finset.eq_of_subset_of_card_le (mem_cone.mp sub) (by
      rw [Finset.card_singleton]
      exact Finset.card_pos.mpr ne)).symm
  have eq : sharedOnly a C u = sharedOnly a C v :=
    congrArg Prod.fst ((block_eq _).mp h C hc)
  simpa [sharedOnly,big] using eq

/-- The conditional cost of the shared slots touching i, given the
other readers' reports, is covered by those readers' excess. -/
theorem shared_uncertainty (i : I) :
    μ.given (block (sharedOnly a) (cone {i})) (block y (Finset.univ.erase i)) ≤
      μ.score a (Finset.univ.erase i) - μ.joint y (Finset.univ.erase i) := by
  unfold given
  apply sub_le_sub _ le_rfl
  refine le_trans ?_ (μ.score_lower a _)
  exact μ.H_mono fun _ _ h => Prod.ext (shared_other a i h) (d.on_block _ h)

end Rati.Condensation.Law
