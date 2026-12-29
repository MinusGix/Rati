/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ExperimentFactors
import Rati.Learning.ProfileDecision

/-!
# Any number of menus and any continuous description of the gaps

A quantity with the same fibers as the essential gaps can be used in
place of their vector. The task index may range over a continuum. The
guarantee is for each fixed task and can be uniform over parameters.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B I D : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    [Fintype B] [Nonempty B] [MetricSpace D]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A} {M : Mixtures Θ}
    {u : I → Θ → B → ℝ} {F : Θ → D}

omit [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype B] [Nonempty B]
    [MetricSpace D] in
theorem fromGaps_of_eq (he : ∀ x y, gapProfile u x = gapProfile u y → F x = F y) :
    FromGaps u F := fun x y h => he x y (gapProfile_eq.mpr h)

omit [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ] [Fintype B] [Nonempty B]
    [MetricSpace D] in
theorem one_profile (he : ∀ x y, F x = F y → gapProfile u x = gapProfile u y)
    (i : I) (x y : Θ) (h : F x = F y) :
    gapProfile (fun _ : Unit => u i) x = gapProfile (fun _ : Unit => u i) y :=
  gapProfile_eq.mpr fun _ => gapProfile_eq.mp (he x y h) i

theorem actions_of_factor (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hf : Continuous F) (he : ∀ x y, F x = F y → gapProfile u x = gapProfile u y)
    {T : Rule A D} (ht : Consistent P F T) (i : I) : ∃ R, Acts P (actionRegret (u i)) R := by
  obtain ⟨R, hr⟩ := ht.factor hf (continuous_gapProfile (u := fun _ : Unit => u i)
    (fun _ => hu i)) (one_profile he i)
  exact acts_of_profile (u := fun _ : Unit => u i) (fun _ => hu i) (fun _ => ha i) hr ()

theorem uniform_actions_of_factor (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hf : Continuous F) (he : ∀ x y, F x = F y → gapProfile u x = gapProfile u y)
    (ht : Estimable P F) (i : I) : ∃ R, ActsUniformly P (actionRegret (u i)) R := by
  have hr := ht.factor hf (continuous_gapProfile (u := fun _ : Unit => u i)
    (fun _ => hu i)) (one_profile he i)
  exact uniform_actions_of_profile (u := fun _ : Unit => u i)
    (fun _ => hu i) (fun _ => ha i) hr ()

theorem SimulatesMix.factor_pointwise (h : SimulatesMix P P M)
    (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hf : Continuous F) (he : ∀ x y, F x = F y ↔ gapProfile u x = gapProfile u y) :
    (∀ i, ∃ R, Acts P (actionRegret (u i)) R) ↔ ∃ T, Consistent P F T :=
  ⟨fun hr => h.read hu ha hr hf (fromGaps_of_eq fun x y => (he x y).mpr),
    fun ⟨_, ht⟩ => actions_of_factor hu ha hf (fun x y => (he x y).mp) ht⟩

theorem SimulatesMix.factor_uniform (h : SimulatesMix P P M)
    (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hf : Continuous F) (he : ∀ x y, F x = F y ↔ gapProfile u x = gapProfile u y) :
    (∀ i, ∃ R, ActsUniformly P (actionRegret (u i)) R) ↔ Estimable P F :=
  ⟨fun hr => h.estimate hu ha hr hf (fromGaps_of_eq fun x y => (he x y).mpr),
    uniform_actions_of_factor hu ha hf (fun x y => (he x y).mp)⟩

end Rati.Learning.Experiments
