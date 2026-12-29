/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalModulation
import Rati.LogicalInduction.UniversalRamp

/-!
# A path at the boundary of daily feasibility

Start with a safe price path and a bounded, slowly moving displacement
that does not tend to zero. Increase the displacement as far as daily
safety permits, waiting for each increase to become admissible. A
single resulting market has bounded variation and safe quotes on each
late day. Its depth cannot be uniform. The argument works over the
rationals without taking a supremum in the field.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {H : Market Φ R}

/-- A separate depth bound is permitted for each sufficiently late day. -/
def Daily (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) : Prop :=
  ∃ m, ∀ i ≥ m, ∃ K, Centered (W.atDay i) eval (P i) K

namespace Boundary

/-- Test one scale on one date. -/
def allows (W : WorldStream World) (eval : World → Φ → R) (P H : Market Φ R)
    (i : ℕ) (c : R) : Prop :=
  ∃ K, Centered (W.atDay i) eval (P i + c • H i) K

variable [Archimedean R]

theorem zero (safe : IsLogicalInductorStream W eval Set.univ P) (H : Market Φ R) :
    (0:R) ∈ EventualScales (allows W eval P H) := by
  obtain ⟨a, K, _, center⟩ := depth_of_li safe
  exact ⟨le_rfl, a, fun i hi => ⟨K, by simpa using center i hi⟩⟩

/-- An unbounded set of scales would force the original direction to
vanish in relative units. -/
theorem bounded (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (apart : ¬ Approaches W eval 0 H) :
    BddAbove (EventualScales (allows W eval P H)) := by
  by_contra unbounded
  apply apart
  intro ε pos
  obtain ⟨a, _, _, center⟩ := depth_of_li safe
  obtain ⟨c, ⟨nn, b, allowed⟩, large⟩ := not_bddAbove_iff.mp unbounded (1/ε)
  have pc := lt_trans (by positivity) large
  have room : 1 ≤ c * ε := ((div_lt_iff₀ pos).mp large).le
  refine ⟨max a b, fun i hi q d hd width => ?_⟩
  obtain ⟨_, right⟩ := allowed i ((le_max_right ..).trans hi)
  have h := (center i ((le_max_left ..).trans hi)).within_one right (live i) q d hd width
  rw [value_add_left, value_smul_left, sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos pc] at h
  rw [Pi.zero_apply, value_zero_left, zero_sub, abs_neg]
  apply le_of_mul_le_mul_left _ pc
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right room hd)

/-- A nonvanishing admissible direction lets us construct quotes
which individually have finite depth and whose variation is bounded,
but which fail unrestricted safety. -/
theorem example_of_direction (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (dir : Direction W eval H) (apart : ¬ Approaches W eval 0 H) :
    ∃ Q, Daily W eval Q ∧ FiniteVariation W eval Q ∧
      ¬ IsLogicalInductorStream W eval Set.univ Q := by
  have cap := bounded live safe apart
  obtain ⟨a, mono, ok, daily, top⟩ := ramp (zero safe H) cap
  let U : Market Φ R := fun i => a i • H i
  have nn (i : ℕ) := (ok i).1
  have cost := dir.modulate mono nn (cap.mono (Set.range_subset_iff.mpr ok))
  have var : FiniteVariation W eval (P + U) := by
    simpa only [one_smul] using (variation_of_li safe).add_smul cost.2 1
  refine ⟨P + U, daily, var, fun guess => ?_⟩
  obtain ⟨c, pos, further⟩ := dir.tilt guess
  obtain ⟨m, ready⟩ := top (c/4) (by positivity)
  obtain ⟨s, K, _, left⟩ := depth_of_li safe
  obtain ⟨t, L, _, right⟩ := depth_of_li further
  let b := a m + c/2
  have above : b ∈ EventualScales (allows W eval P H) := by
    refine ⟨add_nonneg (nn _) (by positivity), max m (max s t), fun i hi => ?_⟩
    have r : Centered (W.atDay i) eval (P i + (a i + c) • H i) L := by
      rw [add_smul, ← add_assoc]
      exact right i (by omega)
    exact ⟨_, (left i (by omega)).between r (live i) (add_nonneg (nn _) (by positivity))
      (add_le_add (mono (by omega : m ≤ i)) (by linarith))⟩
  have bad := ready m le_rfl b above
  unfold b at bad
  linarith

end Boundary
end Rati.LogicalInduction.Universal
