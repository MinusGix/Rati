/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchLookahead
import Rati.LogicalInduction.UniversalComparison
import Rati.LogicalInduction.UniversalIntervalStability
import Rati.LogicalInduction.UniversalVanishing

/-!
# A numerical target for unrestricted safety on the binary tree

The hindsight target at day `i` is the midpoint after seeing `i+1`
further bits. The entire safety criterion reduces to bounded partial
sums of absolute errors, weighted by the reciprocal of today's width.
This works even if the nested intervals have no common point in the
price field.
-/

namespace Rati.LogicalInduction.Branching

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {P Q : Market Unit R} {x : Path} {i : ℕ}

/-- The relative error uses today's interval, prior to the new bit. -/
def relative (P Q : Market Unit R) (i : ℕ) :=
  |P i () - Q i ()| / (2 * radius R i)

theorem relative_nn (P Q : Market Unit R) (i : ℕ) : 0 ≤ relative P Q i :=
  div_nonneg (abs_nonneg _) (by have := radius_pos R i; positivity)

theorem close_iff (x : Path) (P Q : Market Unit R) :
    Close (stream R x) payoff P Q ↔ FiniteCost (relative P Q) := by
  constructor
  · rintro ⟨m, g, budget, near⟩
    apply budget.of_eventually_le (relative_nn _ _)
    refine ⟨m, fun i hi => ?_⟩
    have pos := radius_pos R i
    exact (div_le_iff₀ (by positivity)).mpr ((within_iff pos.le (budget.1 i)).mp (near i hi))
  intro budget
  refine ⟨0, _, budget, fun i _ => (within_iff (radius_pos R i).le (budget.1 i)).mpr ?_⟩
  have pos := radius_pos R i
  rw [relative, div_mul_cancel₀ _ (by positivity)]

theorem contracts (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (x : Path) :
    Contracts (stream R x) payoff := by
  refine ⟨1, 0, fun i _ q unit => (spread_iff (radius_pos R _).le).mpr ?_⟩
  rw [radius_succ]
  linarith [(spread_iff (radius_pos R _).le).mp unit]

/-- Comparison with any one known safe path. -/
theorem safe_iff_relative [Archimedean R]
    (safe : IsLogicalInductorStream (stream R x) payoff Set.univ P) (Q : Market Unit R) :
    IsLogicalInductorStream (stream R x) payoff Set.univ Q ↔ FiniteCost (relative P Q) :=
  ((contracts R x).safe_iff (fun i => ⟨_, possible R x i⟩) safe).trans (close_iff ..)

/-- Midpoint of a later interval on the actual path. No limit in
the quote field is required. -/
def target (R : Type*) [Field R] (x : Path) : Market Unit R :=
  fun i => payoff (center R x (i + (i + 1)))

theorem target_safe (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (x : Path) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (target R x) := by
  let f : Rule Bool := fun _ => x
  have online : Online f := fun _ _ _ _ => rfl
  have exactPath (i : ℕ) : x = rollout f x i :=
    rollout_unique online (Same.refl x i) (fun _ _ => rfl)
  have eq : target R x = forecast R f x := by
    funext i
    rw [forecast, ← exactPath]
    rfl
  rw [eq]
  exact safe_of_errors (d := 0) online (fun _ => by simp [errors, f])

theorem target_error (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Path) (i : ℕ) : |target R x i () - center R x i| ≤ 2/3 * radius R i :=
  (centers R x (show i ≤ i + (i + 1) by omega)).trans
    (by linarith [radius_pos R (i + (i + 1))])

/-- Every label is a function of a finite future prefix and takes
values in the original field. -/
theorem target_prefix (R : Type*) [Field R] {x y : Path} {i : ℕ} (h : Same x y (i + (i + 1))) :
    target R x i = target R y i := by
  unfold target
  rw [center_online R x y _ h]

/-- An exact supervised loss for unrestricted safety, with a label that
matures at date `2i+1`. -/
theorem target_iff [Archimedean R] (x : Path) (P : Market Unit R) :
    IsLogicalInductorStream (stream R x) payoff Set.univ P ↔
      FiniteCost (relative (target R x) P) :=
  safe_iff_relative (target_safe R x) P

end Rati.LogicalInduction.Branching
