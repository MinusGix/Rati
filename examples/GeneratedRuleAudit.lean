/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import examples.MinedBoundsCore
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Order.Filter.Prod
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.GCDMonoid.Basic

/-!
# Checking the six rejected proposals

The transfer sample uses Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
These are independent proofs with the complete modules imported. They do
not change the historical failures of the frozen establishment tactic.
Use the generator itself for all six statements, preserving the source
binder order, typeclass parameters and universes.
-/

namespace GeneratedRuleAudit

open Lean Elab in
elab "minedRule% " source:ident : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo source)
  let some ty := MinedBounds.proposal info.type | throwError "No proposal for {source}"
  return ty.instantiateLevelParams info.levelParams (← Meta.mkFreshLevelMVarsFor info)

open Cardinal

/-- The generator retains the hypothesis that the bound is infinite.
Nevertheless zero times the size of the continuum is at most countable. -/
theorem cardinal_false : ¬ (minedRule% Cardinal.mul_le_of_le) := by
  intro claim
  have pair := (claim (a := 0) (b := 2 ^ ℵ₀) (c := ℵ₀) le_rfl).mp (by simp)
  exact (Cardinal.cantor ℵ₀).not_ge pair.2

/-- The two projection hints each require the *other* factor to be
nonzero. Allowing either factor to vanish gives an unconditional repair. -/
theorem cardinal_repaired {a b c : Cardinal} (hc : ℵ₀ ≤ c) :
    a * b ≤ c ↔ a = 0 ∨ b = 0 ∨ (a ≤ c ∧ b ≤ c) := by
  constructor
  · intro small
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr ⟨(Cardinal.le_mul_right hb).trans small,
      (Cardinal.le_mul_left ha).trans small⟩)
  · rintro (rfl | rfl | ⟨ha, hb⟩)
    · simp
    · simp
    · exact Cardinal.mul_le_of_le hc ha hb

/-- Exact side conditions for keeping the proposed right hand side.
They also allow zero factors when the other factor is already small. -/
theorem cardinal_guard_iff {a b c : Cardinal} (hc : ℵ₀ ≤ c) :
    (a * b ≤ c ↔ a ≤ c ∧ b ≤ c) ↔ (a = 0 → b ≤ c) ∧ (b = 0 → a ≤ c) := by
  rw [cardinal_repaired hc]
  constructor
  · intro claim
    exact ⟨fun ha => (claim.mp (.inl ha)).2, fun hb => (claim.mp (.inr (.inl hb))).1⟩
  · rintro ⟨left, right⟩
    refine ⟨?_, fun h => .inr (.inr h)⟩
    rintro (ha | hb | both)
    · exact ⟨ha ▸ zero_le, left ha⟩
    · exact ⟨right hb, hb ▸ zero_le⟩
    · exact both

/-- Project the limit in each coordinate by composition. -/
theorem filter_prod : minedRule% Filter.Tendsto.prodMk := by
  intro α β γ f g h m₁ m₂
  exact ⟨fun t => ⟨Filter.tendsto_fst.comp t, Filter.tendsto_snd.comp t⟩,
    fun p => p.1.prodMk p.2⟩

/-- Each divisibility converse follows by chaining the two nominated
divisibilities. No prepackaged iff lemma is used. -/
theorem euclid_lcm : minedRule% EuclideanDomain.lcm_dvd := by
  intro R inst dec x y z
  exact ⟨fun h => ⟨(EuclideanDomain.dvd_lcm_left x y).trans h,
    (EuclideanDomain.dvd_lcm_right x y).trans h⟩, fun p => EuclideanDomain.lcm_dvd p.1 p.2⟩

theorem euclid_gcd : minedRule% EuclideanDomain.dvd_gcd := by
  intro R inst dec a b c
  exact ⟨fun h => ⟨h.trans (EuclideanDomain.gcd_dvd_left a b),
    h.trans (EuclideanDomain.gcd_dvd_right a b)⟩, fun p => EuclideanDomain.dvd_gcd p.1 p.2⟩

theorem monoid_lcm : minedRule% lcm_dvd := by
  intro α inst self a b c
  exact ⟨fun h => ⟨(dvd_lcm_left a c).trans h, (dvd_lcm_right a c).trans h⟩,
    fun p => lcm_dvd p.1 p.2⟩

theorem monoid_gcd : minedRule% GCDMonoid.dvd_gcd := by
  intro α inst self a b c
  exact ⟨fun h => ⟨h.trans (GCDMonoid.gcd_dvd_left c b), h.trans (GCDMonoid.gcd_dvd_right c b)⟩,
    fun p => GCDMonoid.dvd_gcd p.1 p.2⟩

end GeneratedRuleAudit
