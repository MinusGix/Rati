/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalTilt

/-!
# Varying the size of a direction over time

Changing the multiplier costs its total absolute movement times the
uniform bound on the direction. In particular, any bounded nonnegative
increasing multiplier works, whether or not it has a limit in the field.
One-day depth at intermediate prices is controlled by the two endpoints.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : WorldStream World} {eval : World → Φ → R} {H : Market Φ R}
    {s : Set World} {V B C D : R} {m : ℕ}

/-- Charge the change of scale at today's quote, and the change of the
underlying direction at tomorrow's scale. -/
theorem VariationAt.modulate {a : ℕ → R} (var : VariationAt W eval H m V)
    (hd : 0 ≤ D) (bound : ∀ i ≥ m, Within (W.atDay i) eval 0 (H i) D)
    (cap : ∀ i, |a i| ≤ B)
    (cost : ∀ n ≥ m, ∑ i ∈ Finset.Ico m n, |a (i + 1) - a i| ≤ C) :
    VariationAt W eval (fun i => a i • H i) m (B * V + C * D) := by
  intro n hn live T width
  have step (i : ℕ) (hi : i ∈ Finset.Ico m n) :
      |tick (fun j => a j • H j) i (T i)| ≤
        B * |tick H i (T i)| + |a (i + 1) - a i| * D := by
    have eq : tick (fun j => a j • H j) i (T i) =
        a (i + 1) * tick H i (T i) + (a (i + 1) - a i) * value (H i) (T i) := by
      simp only [tick, value_smul_left]
      ring
    have h := bound i (Finset.mem_Ico.mp hi).1 (T i) 1 zero_le_one (width i hi)
    rw [value_zero_left, zero_sub, abs_neg, mul_one] at h
    rw [eq]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (cap _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  refine le_trans (Finset.sum_le_sum step) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (var n hn live T width) ((abs_nonneg _).trans (cap 0)))
    (mul_le_mul_of_nonneg_right (cost n hn) hd)

private theorem modulate_of_bounds (dir : Direction W eval H) {a : ℕ → R}
    (cap : ∀ i, |a i| ≤ B)
    (cost : ∀ m n, m ≤ n → ∑ i ∈ Finset.Ico m n, |a (i + 1) - a i| ≤ C) :
    Direction W eval (fun i => a i • H i) := by
  obtain ⟨⟨m, D, hd, bound⟩, n, V, var⟩ := dir
  have hb := (abs_nonneg _).trans (cap 0)
  refine ⟨⟨m, B * D, mul_nonneg hb hd, fun i hi => ?_⟩,
    max m n, _, (var.later (le_max_right ..)).modulate hd
      (fun j hj => bound j ((le_max_left ..).trans hj)) cap (cost _)⟩
  have h := (bound i hi).tilt 0 (a i)
  rw [zero_add] at h
  exact h.mono (mul_le_mul_of_nonneg_right (cap i) hd)

/-- Bounded total absolute movement suffices, even for multipliers that
oscillate or change sign. -/
theorem Direction.modulate_of_variation (dir : Direction W eval H) {a : ℕ → R}
    (cost : FiniteCost (fun i => |a (i + 1) - a i|)) :
    Direction W eval (fun i => a i • H i) := by
  obtain ⟨B, cap⟩ := cost.2
  apply modulate_of_bounds (B := B + |a 0|) (C := B) dir
  · intro i
    have h := (Finset.abs_sum_le_sum_abs _ _).trans (cap i)
    rw [Finset.sum_range_sub a i] at h
    rw [← sub_add_cancel (a i) (a 0)]
    exact (abs_add_le ..).trans (add_le_add h le_rfl)
  · intro m n _
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
      (fun _ _ _ => abs_nonneg _)) (cap n)

/-- For a nonnegative increasing multiplier, its upper bound pays for
both its size and its entire movement. -/
theorem Direction.modulate (dir : Direction W eval H) {a : ℕ → R} (mono : Monotone a)
    (nn : ∀ i, 0 ≤ a i) (bounded : BddAbove (Set.range a)) :
    Direction W eval (fun i => a i • H i) := by
  obtain ⟨B, upper⟩ := bounded
  have cap (i : ℕ) : a i ≤ B := upper (Set.mem_range_self i)
  apply modulate_of_bounds (B := B) (C := B) dir
  · intro i
    rw [abs_of_nonneg (nn i)]
    exact cap i
  · intro m n hn
    have step (i : ℕ) : |a (i + 1) - a i| = a (i + 1) - a i :=
      abs_of_nonneg (sub_nonneg.mpr (mono (Nat.le_succ _)))
    simp only [step, Finset.sum_Ico_sub a hn]
    exact (sub_le_self _ (nn m)).trans (cap n)

/-- An intermediate price pays every floor with at least the weaker of
the two endpoint guarantees. The direction can have either sign on a
particular test portfolio. -/
theorem Centered.between {p h : Φ → R} {c d K L : R} (left : Centered s eval p K)
    (right : Centered s eval (p + d • h) L) (live : s.Nonempty) (nn : 0 ≤ c) (le : c ≤ d) :
    Centered s eval (p + c • h) (max K L) := by
  rw [centered_floor_iff]
  intro q b low w hw
  have endpoint {p' : Φ → R} {A : R} (center : Centered s eval p' A)
      (cap : A ≤ max K L) (less : value p' q ≤ value (p + c • h) q) :
      value (eval w) q - b ≤ (max K L + 1) * (value (p + c • h) q - b) := by
    have pos := BooleanFrontier.centered_nonneg center live
    have floor := center.respects pos (Within.refl _ _ _ (by positivity)) q b low live
    refine (centered_floor_iff.mp center q b low w hw).trans ?_
    exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr floor) (by linarith)
  rcases le_total 0 (value h q) with up | down
  · apply endpoint left (le_max_left ..)
    rw [value_add_left, value_smul_left]
    exact le_add_of_nonneg_right (mul_nonneg nn up)
  · apply endpoint right (le_max_right ..)
    rw [value_add_left, value_add_left, value_smul_left, value_smul_left]
    exact add_le_add le_rfl (mul_le_mul_of_nonpos_right le down)

end Rati.LogicalInduction.Universal
