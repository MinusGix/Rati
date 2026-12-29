/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalSteps

/-!
# Reading a static market on a different clock

A nondecreasing unbounded clock can skip dates or repeat a forecast
arbitrarily often. On a constant stream of evidence, reindexing a safe
market this way preserves both safety and the complete limiting forecast.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {f : ℕ → ℕ}

theorem close_of_eventually_eq (same : ∀ i ≥ m, P i = Q i) :
    Close W eval P Q := by
  refine ⟨m, fun _ => 0, ⟨fun _ => le_rfl, 0, by simp⟩, fun i hi => ?_⟩
  rw [same i hi]
  exact Within.refl _ _ _ le_rfl

variable [Archimedean R]

theorem Close.approaches (h : Close W eval P Q) : Approaches W eval P Q := by
  obtain ⟨_, _, budget, near⟩ := h
  exact near.approaches budget

/-- The calendar need not be strictly increasing or have bounded gaps. -/
theorem static_clock (live : s.Nonempty) (mono : Monotone f) (late : ∀ i, ∃ k, i ≤ f k)
    (safe : IsLogicalInductorStream (.const s) eval Set.univ P) :
    IsLogicalInductorStream (.const s) eval Set.univ (P ∘ f) ∧
      Approaches (.const s) eval P (P ∘ f) := by
  obtain ⟨cap, ⟨a, K, one, deep⟩, var⟩ := unrestricted_iff.mp safe
  have sample : FiniteVariation (.const s) eval (P ∘ f) := by
    obtain ⟨m, g, cost, step⟩ := var.steps (fun _ => live)
    obtain ⟨k, hk⟩ := late m
    apply variation_of_steps (m := k) (cost.blocks mono)
    intro i hi
    exact within_of_steps step (hk.trans (mono hi)) (mono (Nat.le_succ _))
  obtain ⟨j, hj⟩ := late a
  refine ⟨unrestricted_iff.mpr ⟨cap, ⟨j, K, one, fun i hi =>
    deep (f i) (hj.trans (mono hi))⟩, sample⟩, ?_⟩
  intro ε pos
  obtain ⟨t, _, quiet⟩ := var.small 0 pos
  obtain ⟨k, hk⟩ := late t
  refine ⟨max t k, fun i hi q d nn width => ?_⟩
  have ti := (le_max_left ..).trans hi
  have tf := hk.trans (mono ((le_max_right ..).trans hi))
  rw [mul_comm, Function.comp_apply]
  rcases le_total i (f i) with le | le
  · rw [abs_sub_comm]
    exact (quiet.later ti).distance_nonneg le live nn width
  exact (quiet.later tf).distance_nonneg le live nn width

end Rati.LogicalInduction.Universal
