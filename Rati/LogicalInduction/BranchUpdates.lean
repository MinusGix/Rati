/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchTarget
import Rati.LogicalInduction.UniversalIntervalUpdates
import Rati.LogicalInduction.UniversalLabels

/-!
# An exact loss settled after the next quote

No delayed label is needed to assess a feasible price stream on the
binary tree. The entire overnight payment is observable from the two
consecutive quotes. Without imposing feasibility, a separate comparison
with the public midpoint fixes the unknown absolute level.
-/

namespace Rati.LogicalInduction.Branching

open Universal Universal.Interval Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {P Q : Market Unit R} {x : Path} {i m n : ℕ} {V : R}

/-- Neither this number nor the units in which it is measured depend on
the outcome bit, even though the next quote can depend on that bit. -/
def revision (P : Market Unit R) (i : ℕ) : R :=
  |P (i + 1) () - P i ()| / (2 * radius R i)

theorem revision_nn (P : Market Unit R) (i : ℕ) : 0 ≤ revision P i :=
  div_nonneg (abs_nonneg _) (by have := radius_pos R i; positivity)

/-- Exact finite-horizon accounting, without a feasibility assumption. -/
theorem revisions_iff (x : Path) (P : Market Unit R) (m : ℕ) (V : R) :
    VariationAt (stream R x) payoff P m V ↔ ∀ n ≥ m, ∑ i ∈ Ico m n, revision P i ≤ V := by
  refine ⟨fun var _ hn => (tree R x).revision_bound var hn, ?_⟩
  intro cap n hn _ H unit
  refine le_trans (sum_le_sum ?_) (cap n hn)
  intro i hi
  have pos := radius_pos R i
  refine (tree R x).tick_le (P := P) (revision_nn P i) ?_ (unit i hi)
  change |P (i + 1) () - P i ()| ≤ 2 * radius R i * revision P i
  rw [revision, mul_div_cancel₀ _ (by positivity)]

theorem variation_iff (x : Path) (P : Market Unit R) :
    FiniteVariation (stream R x) payoff P ↔ FiniteCost (revision P) := by
  refine ⟨(tree R x).revision_cost, ?_⟩
  rintro ⟨_, B, bound⟩
  exact ⟨0, B, (revisions_iff ..).mpr (fun n _ => by simpa using bound n)⟩

theorem radius_cost (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    FiniteCost (radius R) := by
  refine ⟨fun i => (radius_pos R i).le, 2/3, fun n => ?_⟩
  have step (i : ℕ) : radius R i = (4/3) * (radius R i - radius R (i+1)) := by
    rw [radius_succ]; ring
  calc
    _ = ∑ i ∈ range n, (4/3) * (radius R i - radius R (i+1)) :=
      sum_congr rfl (fun i _ => step i)
    _ ≤ 2/3 := by
      rw [← mul_sum, sum_range_sub', show radius R 0 = 1/2 by simp [radius]]
      linarith [radius_pos R n]

variable [Archimedean R]

/-- If the learner outputs a price in the public interval, only its
consecutive revisions need ever be checked. -/
theorem updates_iff (x : Path) (P : Market Unit R) :
    IsLogicalInductorStream (stream R x) payoff Set.univ P ↔
      (∃ m, ∀ i ≥ m, |P i () - center R x i| ≤ radius R i) ∧ FiniteCost (revision P) := by
  have keep := persists_of_safe (target_safe R x)
  exact ((tree R x).updates_iff (P := P) (contracts R x).resolves).trans (and_iff_right keep)

/-- The public midpoint is an adequate absolute label. It can be
arbitrarily far in units of the ever smaller overnight budget. -/
theorem midpoint_labels (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (x : Path) : Labels (stream R x) payoff (tree R x).market := by
  intro _ ε pos
  obtain ⟨m, _, small⟩ := (radius_cost R).small 0 pos
  refine ⟨m, fun i hi w hw => ?_⟩
  change |center R x i - w| ≤ ε
  rw [abs_sub_comm]
  exact le_trans hw (small i hi)

/-- There is no requirement that quotes remain inside the interval in
this test. A good path will in fact do so eventually. -/
theorem revisit_iff (x : Path) (P : Market Unit R) :
    IsLogicalInductorStream (stream R x) payoff Set.univ P ↔
      Revisits P (tree R x).market ∧ FiniteCost (revision P) := by
  have cap := fun n => finiteUpside_of_initial (A := Set.univ) (tree R x).bounded n
  have keep := persists_of_safe (target_safe R x)
  rw [(midpoint_labels R x).safe_iff (tree R x).live, and_iff_right cap,
    and_iff_right keep, variation_iff]

end Rati.LogicalInduction.Branching
