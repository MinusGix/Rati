/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RationalCounts
import Rati.Condensation.RationalZero
import Rati.Condensation.ZeroRefinement

/-!
# The free inspection dichotomy for rational sources
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E}
    {x : Bool → E → X} {K : Channel E D ℝ} {n r : ℕ}

theorem ExactCode.zero_direct (a : ExactCode μ x K n r 0) (l : 0 < n) (k : 1 ≤ r) :
    directPrice μ x K = 0 := by
  classical
  have v := exact_on_id.mpr a
  have b := v.perfect l (fun _ _ _ e => e) le_rfl
  exact v.shared_zero k l (fun i => visible x _ (Finset.mem_univ i))
    (perfect_information b) (fun _ _ _ e => e) le_rfl

theorem FreeOrders.direct (a : FreeOrders (ExactCode μ x K)) : directPrice μ x K = 0 := by
  obtain ⟨n,l⟩ := a.one
  exact l.zero_direct (Nat.succ_pos _) le_rfl

/-- Unbounded orders force a fixed positive fraction. No restriction on the
reports, the target probabilities or the way the source is presented. -/
theorem free_orders_iff (a : μ.Rational) :
    FreeOrders (ExactCode μ x K) ↔ FreeFraction (ExactCode μ x K) := by
  classical
  refine ⟨fun h => ?_,FreeFraction.orders⟩
  let b := part x Finset.univ
  let j := Set.rangeFactorization b
  obtain ⟨σ,u⟩ := μ.to_range b
  obtain ⟨N,W,l,s,c⟩ := (a.push u).weights
  have read (i) : FactorsThrough j (x i) :=
    fun _ _ e => Subtype.ext (visible x _ (Finset.mem_univ i) e)
  have common : info μ x = μ.H j := (perfect_information (direct_zero_iff.mp h.direct).1).trans
    (μ.H_congr (fun _ _ => ⟨fun a => Subtype.ext a,fun a => congrArg Subtype.val a⟩))
  exact (rational_orders_iff u read common s l c).mp h

end Rati.Condensation.TwoReader.Experiment
