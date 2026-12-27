/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CopyOrders

/-!
# When one free observation suffices to repeat any experiment
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Filter
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J}
    {K : Channel E D ℝ} {n r : ℕ} {m d k : ℕ}

/-- An isolated copy of the common letter promotes a single free
inspection of any channel to all orders. The other k letters of
the original test become independent draws at each inspected slot. -/
theorem ExactCode.repeat_order (a : ExactCode μ x K (k + 1) 1 0)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    {f : (Fin m → J) → J} (b : IsolatedDraw σ σ 1 f)
    (l : (2 * (k * m ^ d + 1)) ^ 2 ≤ n) : ExactCode μ x K n (2 ^ d) 0 := by
  have e := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp (a.zero_direct (Nat.succ_pos _) le_rfl)).2
  obtain ⟨G, _, ρ, p, t, g, rfl⟩ := μ.realize_channel K
  have v := (labelMap_iff g u e read common (fun _ _ _ h => h) le_rfl).mp
    (exact_on_id.mpr a)
  exact exact_on_id.mp ((labelMap_iff g u e read common (fun _ _ _ h => h) le_rfl).mpr
    (v.replay (power_supply b k d l)))

/-- The assumption concerns the common law alone. It holds if
that law admits a free pair of copies at any positive length. -/
theorem repeat_iff_one (u : μ.Push σ j)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (b : ∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2) :
    FreeOrders (ExactCode μ x K) ↔ ∃ k : ℕ, ExactCode μ x K (k + 1) 1 0 := by
  refine ⟨FreeOrders.one, ?_⟩
  rintro ⟨k, a⟩ R
  obtain ⟨m, f, h⟩ := (supply_order_iff (r := 1)).mp b
  exact ⟨_, _, by positivity, Nat.lt_two_pow_self, a.repeat_order u read common h le_rfl⟩

/-- A pair is a universal test of the ability to print tags
which are deterministically sampleable from a fixed shared block. -/
theorem copy_universal_iff (σ : Law J) :
    (∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2) ↔
    ∀ (D : Type) [Fintype D] (κ : Law D) (k : ℕ) (q : (Fin k → J) → D),
      (σ.iid k).Push κ q → ∀ r : ℕ, ∀ᶠ n : ℕ in Filter.atTop, Supplies σ κ n r := by
  constructor
  · intro b D _ κ k q a r
    obtain ⟨m, f, h⟩ := (supply_order_iff (r := 1)).mp b
    refine (Filter.eventually_ge_atTop ((2 * (k * m ^ r + 1)) ^ 2)).mono fun n l => ?_
    exact ((power_supply h k r l).map a).mono Nat.lt_two_pow_self.le
  intro s
  exact ((Filter.eventually_gt_atTop 0).and (s J σ 1 _ (σ.iid_at 1 0) 2)).exists

end Rati.Condensation.TwoReader.Experiment
