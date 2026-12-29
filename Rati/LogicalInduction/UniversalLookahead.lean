/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDaily
import Rati.LogicalInduction.UniversalObservation
import Rati.LogicalInduction.UniversalSteps

/-!
# Looking far enough into the evidence

At each starting date require one later date to shrink every
unit-spread portfolio to the desired precision. The delay may depend
on the starting date and precision. Sampling an arbitrary live world
after suitable such horizons gives a market with bounded variation,
even on uncountable languages over an incomplete field.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {K B V d : R} {L m n t : ℕ} {T : Trader Φ R}


variable {f : ℕ → ℕ} {e : ℕ → R}

/-- The precision is uniform over the directions available *at a fixed date*. -/
def UniformlyResolves (W : WorldStream World) (eval : World → Φ → R) : Prop :=
  ∀ i, ∀ ε : R, 0 < ε → ∃ n ≥ i, ∀ q, Spread (W.atDay i) eval q 1 →
    Spread (W.atDay n) eval q ε

/-- A horizon for simultaneous resolution. -/
structure Horizon (W : WorldStream World) (eval : World → Φ → R)
    (f : ℕ → ℕ) (e : ℕ → R) : Prop where
  later : ∀ i, i ≤ f i
  mono : Monotone f
  small : ∀ i q, Spread (W.atDay i) eval q 1 → Spread (W.atDay (f i)) eval q (e i)

/-- The sampling can depend on the whole evidence stream. -/
def Samples (W : WorldStream World) (eval : World → Φ → R)
    (f : ℕ → ℕ) (P : Market Φ R) : Prop :=
  ∀ i, ∃ w ∈ W.atDay (f i), P i = eval w

omit [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem samples_exist (live : ∀ n, (W.atDay n).Nonempty) (eval : World → Φ → R) (f : ℕ → ℕ) :
    ∃ P, Samples W eval f P := by
  choose w hw using live
  exact ⟨fun i => eval (w (f i)), fun i => ⟨w (f i), hw _, rfl⟩⟩

omit [IsStrictOrderedRing R] in
theorem UniformlyResolves.resolves (all : UniformlyResolves W eval) : Resolves W eval := by
  intro i q wide ε pos
  obtain ⟨n, le, small⟩ := all i ε pos
  exact ⟨n, le, small q wide⟩

omit [IsStrictOrderedRing R] in
theorem UniformlyResolves.horizon (all : UniformlyResolves W eval) (pos : ∀ i, 0 < e i) :
    ∃ f, Horizon W eval f e := by
  choose t step small using fun i => all i _ (pos i)
  let f (i : ℕ) := (range (i+1)).sup t
  have le (i) : t i ≤ f i := le_sup (mem_range.mpr (Nat.lt_succ_self _))
  exact ⟨f, fun i => (step i).trans (le i), fun _ _ h => sup_mono (range_mono
    (Nat.succ_le_succ h)), fun i q wide => (small i q wide).mono (W.anti (le i))⟩

/-- Geometric lookahead needs no Archimedean assumption. -/
theorem Contracts.horizon (h : Contracts W eval) :
    ∃ f, Horizon W eval f (fun i => (1 / 2 : R) ^ (i+1)) := by
  obtain ⟨L, t, shrink⟩ := h
  have iter (i) (late : t ≤ i) (q) (wide : Spread (W.atDay i) eval q 1) (k : ℕ) :
      Spread (W.atDay (i + k * L)) eval q ((1/2) ^ k) := by
    induction k with
    | zero => simpa using wide
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ]
      exact ih.contract (by positivity) (shrink _ (late.trans (Nat.le_add_right ..)))
  exact ⟨fun i => t + i + (i+1) * L, fun i => by omega, fun _ _ le =>
    Nat.add_le_add (Nat.add_le_add_left le _) (Nat.mul_le_mul_right _ (Nat.succ_le_succ le)),
    fun i q wide => iter _ (Nat.le_add_right t i) q (wide.mono (W.anti (Nat.le_add_left ..))) _⟩

theorem Contracts.uniform [Archimedean R] (h : Contracts W eval) :
    UniformlyResolves W eval := by
  obtain ⟨f, rule⟩ := h.horizon
  intro i ε pos
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1/2 : R) < 1)
  let j := max n i
  have le : i ≤ j := le_max_right ..
  have cost : (1/2 : R)^(j+1) ≤ ε :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show n ≤ j+1 from
      (le_max_left ..).trans (Nat.le_succ _))).trans small.le
  exact ⟨f j, le.trans (rule.later _), fun q wide a ha b hb =>
    (rule.small j q (wide.mono (W.anti le)) a ha b hb).trans cost⟩

theorem half_cost : FiniteCost (fun i => (1 / 2 : R) ^ (i+1)) := by
  refine ⟨fun i => by positivity, 1, ?_⟩
  rintro (_ | n)
  · simp
  rw [Rati.Math.sum_half_pow_succ]
  exact sub_le_self _ (by positivity)

theorem Horizon.variation (rule : Horizon W eval f e) (cost : FiniteCost e)
    (sample : Samples W eval f P) : FiniteVariation W eval P := by
  apply variation_of_steps (m := 0) cost
  intro i _ q d nn wide
  obtain ⟨w, hw, left⟩ := sample i
  obtain ⟨v, hv, right⟩ := sample (i+1)
  have later := W.anti (rule.mono (Nat.le_succ i)) hv
  have small : Spread (W.atDay (f i)) eval q (e i * d) := by
    rcases nn.eq_or_lt with rfl | pos
    · rw [mul_zero]
      exact wide.mono (W.anti (rule.later i))
    rw [mul_comm]
    exact wide.contract pos (rule.small i)
  simp only [left, right]
  exact abs_sub_le_iff.mpr ⟨small _ hw _ later, small _ later _ hw⟩

theorem Horizon.safe [Archimedean R] (rule : Horizon W eval f e) (cost : FiniteCost e)
    (all : Resolves W eval) (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (keep : Persists W eval) (sample : Samples W eval f P) :
    IsLogicalInductorStream W eval Set.univ P := by
  refine all.safe_iff.mpr ⟨cap, keep, ⟨0, fun i _ q b low _ => ?_⟩, rule.variation cost sample⟩
  obtain ⟨w, hw, eq⟩ := sample i
  rw [eq]
  exact low _ (W.anti (rule.later i) hw)

end Rati.LogicalInduction.Universal
