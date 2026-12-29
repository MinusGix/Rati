/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFundingGapMarket

/-!
# The first reserve identifies a least upper bound

Buying one share at the second quote forces the reserve above every
parameter. For every upper bound below one, a suitable short position
at the first quote forces the reserve below that upper bound. Both tests
are linear, including when the required endpoint lies outside the field.
-/

namespace Rati.LogicalInduction.Universal.FundingGap.Family

open Rati.LogicalInduction.Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (A : Family R) {r y t : R} {u : ℕ → R}

/-- Every parameter finances that fraction of the next quote. -/
theorem carry_point (hr : r ∈ A.points) :
    Carries (A.stream.atDay 0) payoff (prices R 0) (prices R 1) r := by
  refine ⟨by linarith [A.lower r hr], fun q b low => ?_⟩
  have lim := mul_le_mul_of_nonneg_right (low _ (A.first_end hr)) (A.below_one hr).le
  simp [scalar_value, prices, payoff, mul_assoc, inv_mul_cancel₀ (A.below_one hr).ne'] at lim ⊢
  linarith

/-- A short position with floor -1 tests any upper bound below one. -/
theorem upper_test (hy : y ∈ upperBounds A.points) (lt : y < 1)
    (w) (hw : w ∈ A.stream.atDay 0) : -1 ≤ (y - 1) * w := by
  obtain ⟨_, r, hr, hi⟩ := A.initial hw
  have pos := sub_pos.mpr lt
  have bound := hi.trans (one_div_le_one_div_of_le pos (sub_le_sub_left (hy hr) 1))
  rw [le_div_iff₀ pos] at bound
  linarith

theorem carry_bound (pay : Carries (A.stream.atDay 0) payoff (prices R 0) (prices R 1) t) :
    t ∈ lowerBounds (upperBounds A.points) := by
  intro y hy
  rcases le_or_gt 1 y with high | lt
  · exact pay.le_one.trans high
  let q : Portfolio Unit R := Finsupp.single () (y - 1)
  have low (w) (hw : w ∈ A.stream.atDay 0) : -1 ≤ value (payoff w) q := by
    simpa only [q, value_single, payoff] using A.upper_test hy lt w hw
  have paid := pay.2 q (-1) low
  simp only [q, value_single, prices, payoff] at paid
  simpa using paid

/-- The entire set of admissible discounts is determined by the cut. -/
theorem carries_iff :
    Carries (A.stream.atDay 0) payoff (prices R 0) (prices R 1) t ↔
      0 ≤ t ∧ t ∈ lowerBounds (upperBounds A.points) := by
  refine ⟨fun h => ⟨h.1, A.carry_bound h⟩, ?_⟩
  rintro ⟨nn, below⟩
  refine ⟨nn, fun q b low => ?_⟩
  have pos : 0 ≤ value (prices R 1) q - b := sub_nonneg.mpr
    (low 0 (A.common 0 (by norm_num) zero_le_one))
  rcases pos.eq_or_lt with eq | lt
  · rw [← eq, mul_zero]
    exact sub_nonneg.mpr (A.admissible 0 _ _ low (A.nonempty 0))
  exact (le_div_iff₀ lt).mp (below fun _ hr => (le_div_iff₀ lt).mpr ((A.carry_point hr).2 _ _ low))

theorem best_iff :
    BestCarry (A.stream.atDay 0) payoff (prices R 0) (prices R 1) t ↔ IsLUB A.points t := by
  constructor
  · intro best
    exact ⟨fun _ hr => best.2 (A.carry_point hr), A.carry_bound best.1⟩
  intro lub
  obtain ⟨r, hr⟩ := A.live
  have nn : 0 ≤ t := by linarith [A.lower r hr, lub.1 hr]
  exact ⟨A.carries_iff.mpr ⟨nn, lub.2⟩, fun _ h => A.carry_bound h lub.1⟩

/-- The reserve at the second quote already encodes a least upper bound. -/
theorem lub_of_funded (first : u 0 = 1) (cert : Funded A.stream payoff (prices R) u (1 / 4)) :
    IsLUB A.points (u 1) := by
  constructor
  · intro r hr
    let q : Portfolio Unit R := Finsupp.single () 1
    have low (w) (hw : w ∈ A.stream.atDay 1) : -1 ≤ value (payoff w) q := by
      simpa [q, payoff] using (A.later hw).1
    have settle := cert.settle 1 q (-1) low _ (A.later_end hr)
    simp [q, prices, payoff] at settle
    linarith
  apply A.carry_bound
  refine ⟨cert.nonneg 1, fun q b low => ?_⟩
  simpa only [first, one_mul] using cert.carry 0 q b low

/-- Conversely a least upper bound supplies the exact reserve. -/
theorem funded_at_iff :
    (∃ u, u 0 = 1 ∧ u 1 = t ∧ Funded A.stream payoff (prices R) u (1 / 4)) ↔
      IsLUB A.points t := by
  constructor
  · rintro ⟨u, first, rfl, cert⟩
    exact A.lub_of_funded first cert
  intro lub
  let rate := fun i : ℕ => if i = 0 then t else 1
  have best : Rates A.stream payoff (prices R) rate := by
    intro i
    cases i with
    | zero => exact A.best_iff.mpr lub
    | succ i =>
      refine ⟨⟨zero_le_one, fun q b _ => ?_⟩, fun _ pay => Carries.le_one pay⟩
      simp [prices, rate]
  exact ⟨_, balance_zero rate, by rw [balance_succ, balance_zero, one_mul]; rfl,
    best.funded A.admissible (by norm_num) A.wealth⟩

theorem funded_iff_lub :
    (∃ u, u 0 = 1 ∧ Funded A.stream payoff (prices R) u (1 / 4)) ↔ ∃ t, IsLUB A.points t := by
  refine ⟨fun ⟨u, first, cert⟩ => ⟨u 1, A.lub_of_funded first cert⟩, ?_⟩
  rintro ⟨t, lub⟩
  obtain ⟨u, first, _, cert⟩ := A.funded_at_iff.mpr lub
  exact ⟨u, first, cert⟩

end Rati.LogicalInduction.Universal.FundingGap.Family
