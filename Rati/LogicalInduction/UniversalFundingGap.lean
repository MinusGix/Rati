/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFundingGapThreshold

/-!
# Recovering exact reserve certificates requires order completeness

One fixed price path and one fixed budget suffice to test the field.
The only claim pays the world coordinate, bounded by three. Its price
is one on day zero and zero forever after. Every date is live and the
evidence stops changing on day one. Over an incomplete field one can
choose these two evidence sets so no normalized certificate exists at
gross budget four, even though every schedule obeys that bound.
-/

namespace Rati.LogicalInduction.Universal.FundingGap

open Rati.LogicalInduction.Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Clipping at any member of S and rescaling sends an arbitrary
nonempty bounded-above set into the interval [1/2, 2/3]. The inverse
affine map recovers a least upper bound for the original set. -/
theorem family_lub_iff : (∀ A : Family R, ∃ t, IsLUB A.points t) ↔ HasSuprema R := by
  constructor
  · intro all S live cap
    obtain ⟨a, ha⟩ := live
    obtain ⟨b, hb⟩ := cap
    let d := 6 * (b - a + 1)
    have pd : 0 < d := by unfold d; linarith [hb ha]
    let f := fun x : R => 1 / 2 + (max x a - a) / d
    have lo (r) (hr : r ∈ f '' S) : 1 / 2 ≤ r := by
      obtain ⟨x, _, rfl⟩ := hr
      exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (le_max_right ..)) pd.le)
    have hi (r) (hr : r ∈ f '' S) : r ≤ 2 / 3 := by
      obtain ⟨x, hx, rfl⟩ := hr
      have bound := max_le (hb hx) (hb ha)
      unfold f
      rw [← le_sub_iff_add_le', div_le_iff₀ pd]
      unfold d
      linarith
    let A : Family R := ⟨f '' S, ⟨_, a, ha, rfl⟩, lo, hi⟩
    obtain ⟨t, lub⟩ := all A
    refine ⟨a + (t - 1 / 2) * d, ?_, ?_⟩
    · intro x hx
      have le : f x ≤ t := lub.1 ⟨x, hx, rfl⟩
      unfold f at le
      rw [← le_sub_iff_add_le', div_le_iff₀ pd] at le
      linarith [le_max_left x a]
    intro y hy
    have top : t ≤ 1 / 2 + (y - a) / d := by
      apply lub.2
      rintro _ ⟨x, hx, rfl⟩
      exact add_le_add_right (div_le_div_of_nonneg_right
        (sub_le_sub (max_le (hy hx) (hy ha)) le_rfl) pd.le) _
    have le := mul_le_mul_of_nonneg_right top pd.le
    rw [add_mul, div_mul_cancel₀ _ pd.ne'] at le
    linarith
  intro lub A
  exact lub _ A.live ⟨2 / 3, fun _ h => A.upper _ h⟩

theorem missing_family (gap : ¬ HasSuprema R) : ∃ A : Family R, ¬ ∃ t, IsLUB A.points t :=
  not_forall.mp (mt family_lub_iff.mp gap)

/-- Failure already occurs on a bounded, eventually constant evidence
stream. The exact best first-night discount is also missing. -/
theorem counterexample (gap : ¬ HasSuprema R) :
    ∃ W : WorldStream R, (∀ n, (W.atDay n).Nonempty) ∧
      (∀ n, W.atDay (n + 1) = W.atDay 1) ∧ (∀ w ∈ W.atDay 0, |w| ≤ 3) ∧
      Admissible W payoff (prices R) ∧ WealthAt W payoff (prices R) 0 (4 - 1) ∧
      (¬ ∃ r, BestCarry (W.atDay 0) payoff (prices R 0) (prices R 1) r) ∧
      ¬ ∃ u, u 0 = 1 ∧ Funded W payoff (prices R) u (1 / 4) := by
  obtain ⟨A, missing⟩ := missing_family gap
  exact ⟨A.stream, A.nonempty, fun _ => rfl, fun _ h => A.bounded h, A.admissible, A.wealth,
    fun ⟨r, best⟩ => missing ⟨r, A.best_iff.mp best⟩, mt A.funded_iff_lub.mp missing⟩

/-- On an incomplete Archimedean field the same evidence separates
the two sets of budgets at exactly one point. -/
theorem sharp_counterexample [Archimedean R] (gap : ¬ HasSuprema R) :
    ∃ A : Family R, ∀ G : R, 1 ≤ G →
      (WealthAt A.stream payoff (prices R) 0 (G - 1) ↔ 4 ≤ G) ∧
      ((∃ u, u 0 = 1 ∧ Funded A.stream payoff (prices R) u (1 / G)) ↔ 4 < G) := by
  obtain ⟨A, missing⟩ := missing_family gap
  refine ⟨A, fun _ one => ⟨A.wealth_iff, ?_⟩⟩
  simp only [A.funded_iff one, missing, and_false, or_false]

/-- Even restricted to one price path and budget, exact recovery over
all live streams is equivalent to the least-upper-bound property. -/
theorem recovery_iff_complete :
    (∀ W : WorldStream R, (∀ n, (W.atDay n).Nonempty) →
      WealthAt W payoff (prices R) 0 (4 - 1) →
        ∃ u, u 0 = 1 ∧ Funded W payoff (prices R) u (1 / 4)) ↔ HasSuprema R := by
  constructor
  · intro recover
    exact family_lub_iff.mp fun A => A.funded_iff_lub.mp (recover _ A.nonempty A.wealth)
  intro lub W live
  exact (wealth_iff_funded lub live (by norm_num : (1 : R) ≤ 4)).mp

end Rati.LogicalInduction.Universal.FundingGap
