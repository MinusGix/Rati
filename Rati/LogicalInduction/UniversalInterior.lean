/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalIntervalUpdates
import Rati.LogicalInduction.UniversalStart

/-!
# Removing initial arbitrages on a nested interval

On an interval of positive width, only interior prices have a finite
one-day capital factor. Replacing every other submission by the
midpoint leaves any already protected path unchanged and converts
eventually safe paths into paths with a bound from day zero.
-/

namespace Rati.LogicalInduction.Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p : Unit → R} {c r K : R} {P : Market Unit R}

theorem strict_of_centered (pos : 0 < r) (deep : Centered (band c r) payoff p K) :
    |p () - c| < r := by
  have hi := centered_floor_iff.mp deep (Finsupp.single () 1) (c-r)
    (fun w hw => by simp only [value_single, one_mul, payoff]; linarith [(abs_le.mp hw).1])
    _ (right c pos.le)
  have lo := centered_floor_iff.mp deep (Finsupp.single () (-1)) (-(c+r))
    (fun w hw => by simp only [value_single, neg_one_mul, payoff]; linarith [(abs_le.mp hw).2])
    _ (left c pos.le)
  have nn := BooleanFrontier.centered_nonneg deep ⟨_, left c pos.le⟩
  simp only [value_single, one_mul, neg_one_mul, payoff] at hi lo
  rw [abs_lt]
  constructor <;> by_contra! bad
  · have np : p () - (c-r) ≤ 0 := by linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ K+1 by positivity) np]
  have np : -p () - -(c+r) ≤ 0 := by linarith
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ K+1 by positivity) np]

/-- The net one-day capital factor grows as the reciprocal of the
distance to the nearest endpoint. -/
theorem centered_of_strict (h : |p () - c| < r) :
    Centered (band c r) payoff p (2*r / (r - |p () - c|)) := by
  let d := r - |p () - c|
  have hd : 0 < d := sub_pos.mpr h
  have pos : 0 < r := (abs_nonneg _).trans_lt h
  let B := 2*r / d
  have hb : 0 < B := by unfold B; positivity
  intro q risk w hw
  let v := p () + (p () - w) / B
  have delta : |v - p ()| ≤ d := by
    unfold v
    rw [add_sub_cancel_left, abs_div, abs_of_pos hb, div_le_iff₀ hb,
      show d * B = 2 * r by exact mul_div_cancel₀ _ hd.ne']
    exact (abs_sub_le _ c _).trans (by
      rw [abs_sub_comm c w]
      linarith [show |w-c| ≤ r from hw])
  have possible : v ∈ band c r := (abs_sub_le v (p ()) c).trans (by unfold d at *; linarith)
  have low := risk v possible
  rw [profit_value, scalar_value, scalar_value, ← mul_sub, payoff, show v - p () =
    (p () - w) / B from add_sub_cancel_left .., ← mul_div_assoc, le_div_iff₀ hb] at low
  rw [profit_value, scalar_value, scalar_value, payoff]
  change _ ≤ B
  linarith

namespace Bands

variable (a : Bands R)

/-- Preserve exactly the quotes strictly inside the public interval. -/
def repair (P : Market Unit R) : Market Unit R := fun i =>
  if |P i () - a.center i| < a.radius i then P i else payoff (a.center i)

theorem repair_eq_of_centered (pos : ∀ i, 0 < a.radius i)
    {i : ℕ} (deep : Centered (a.worlds.atDay i) payoff (P i) K) : a.repair P i = P i :=
  ite_eq_left (strict_of_centered (pos i) deep)

theorem repair_daily (P : Market Unit R) (i : ℕ) :
    ∃ K, Centered (a.worlds.atDay i) payoff (a.repair P i) K := by
  unfold repair
  split
  · exact ⟨_, centered_of_strict ‹_›⟩
  exact ⟨_, mid _ _⟩

theorem repair_mem (P : Market Unit R) (i : ℕ) : a.repair P i () ∈ a.worlds.atDay i := by
  obtain ⟨_, h⟩ := a.repair_daily P i
  exact mem (a.nn i) h

theorem repair_eq (pos : ∀ i, 0 < a.radius i) (cap : WealthAt a.worlds payoff P 0 K) :
    a.repair P = P :=
  funext fun i => a.repair_eq_of_centered pos (one_day_of_wealth cap (Nat.zero_le i))

theorem repair_wealth [Archimedean R] (pos : ∀ i, 0 < a.radius i)
    (safe : IsLogicalInductorStream a.worlds payoff Set.univ P) :
    ∃ G, 1 ≤ G ∧ WealthAt a.worlds payoff (a.repair P) 0 (G - 1) := by
  refine start_iff.mpr ⟨?_, a.repair_daily P⟩
  obtain ⟨m, _, _, deep⟩ := depth_of_li safe
  have same : NearOn a.worlds payoff P (a.repair P) m (fun _ => 0) := by
    intro i hi
    rw [a.repair_eq_of_centered pos (deep i hi)]
    exact Within.refl _ _ _ le_rfl
  exact same.safe ⟨fun _ => le_rfl, 0, by simp⟩ safe

end Bands
end Rati.LogicalInduction.Universal.Interval
