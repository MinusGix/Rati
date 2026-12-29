/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.Combination

/-!
# Finite continuous tests do not see whether an endpoint is present

Place a prescribed mass at the endpoint and choose the remaining
finite mixture so that all the averages can be reproduced without
ever using the endpoint. Only continuity there is needed.
-/

public section
namespace Rati.Math
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a b w : ℝ} {f : ℝ → E}

/-- Both mixtures have finite support inside the half-open interval.
Adding a prescribed amount of the endpoint to the first gives the
same vector of averages as the second. -/
theorem interior_mixtures (hab : a < b) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hf : ContinuousWithinAt f (Ico a b) b) :
    ∃ x ∈ convexHull ℝ (f '' Ico a b),
      (1-w) • x + w • f b ∈ convexHull ℝ (f '' Ico a b) := by
  let C := convexHull ℝ (f '' Ico a b)
  have hc : Convex ℝ C := convex_convexHull _ _
  have hn : C.Nonempty :=
    ⟨f a,subset_convexHull ℝ _ ⟨a,⟨le_rfl,hab⟩,rfl⟩⟩
  obtain ⟨x,hx⟩ := (intrinsicInterior_nonempty hc).mpr hn
  have hy : f b ∈ intrinsicClosure ℝ C := by
    rw [intrinsicClosure_eq_closure]
    refine closure_mono (subset_convexHull ℝ _) (hf.mem_closure_image ?_)
    rw [closure_Ico hab.ne]
    exact ⟨hab.le,le_rfl⟩
  exact ⟨x,intrinsicInterior_subset hx,intrinsicInterior_subset
    (hc.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hx hy
      ⟨1-w,w,sub_pos.mpr hw.2,hw.1,sub_add_cancel _ _,rfl⟩)⟩

end Rati.Math
