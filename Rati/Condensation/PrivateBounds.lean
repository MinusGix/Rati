/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrivateRecovery

/-!
# How much can private information improve a finite family?
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E F : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype F]
  {X Y : I → Type} {μ : Law E} {ν : Law F} {p : F → E}
  {x : (i : I) → E → X i} {y : (i : I) → F → Y i}
  (push : ν.Push μ p) (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))

include push reads

/-- Any improvement on m readers is bounded in the other direction too.
Allow refinements on an arbitrary probability-preserving extension. -/
theorem bestExcess_coarsen :
    μ.bestExcess x ≤ (Fintype.card I + 1 : ℝ) * ν.bestExcess y +
      (Fintype.card I - 1 : ℝ) * (ν.totalCorrelation y - μ.totalCorrelation x) := by
  obtain ⟨D,_,ρ,q,_,a,_,r,dec,eq⟩ := ν.bestExcess_attained y
  let u := fun i => x i ∘ (p ∘ q)
  let z := fun i => y i ∘ q
  have k := r.comp push
  have small (i) : Function.FactorsThrough (u i) (z i) :=
    fun _ _ e => reads i e
  have cost (A) : ρ.score a A ≤ ρ.joint z A + ν.bestExcess y := by
    rw [show ρ.joint z A = ν.joint y A from r.joint _ _]
    exact (overrun_le_iff _).mp eq.le A
  refine ((addPrivate_decodes u (sharedOnly a)).bestExcess_le (obs := x) k).trans ?_
  apply (overrun_le_iff _).mpr
  intro A
  have bound := ρ.uniform_coarsen small dec (ν.bestExcess_nonneg y) cost A
  rw [show ρ.joint u A = _ from k.joint x A,
      show ρ.totalCorrelation z = _ from r.totalCorrelation y,
      show ρ.totalCorrelation u = _ from k.totalCorrelation x] at bound
  exact bound.trans_eq (by ring)

/-- Private information can help, but can never reduce the optimum
by more than a factor equal to the number of readers plus one. -/
theorem bestExcess_private (same : ν.totalCorrelation y ≤ μ.totalCorrelation x) :
    ν.bestExcess y ≤ μ.bestExcess x ∧
      μ.bestExcess x ≤ (Fintype.card I + 1 : ℝ) * ν.bestExcess y := by
  have h := bestExcess_coarsen push reads
  rw [same.antisymm (totalCorrelation_le push reads),sub_self,mul_zero,add_zero] at h
  exact ⟨bestExcess_of_totalCorrelation push reads same,h⟩

/-- No private refinement creates or destroys a perfect decomposition. -/
theorem perfect_private (same : ν.totalCorrelation y ≤ μ.totalCorrelation x) :
    HasPerfect y ν ↔ HasPerfect x μ := by
  obtain ⟨l,r⟩ := bestExcess_private push reads same
  rw [← ν.bestExcess_eq_zero_iff y,← μ.bestExcess_eq_zero_iff x]
  constructor
  · intro h
    rw [h,mul_zero] at r
    exact r.antisymm (μ.bestExcess_nonneg x)
  exact fun h => (l.trans_eq h).antisymm (ν.bestExcess_nonneg y)

omit push reads in
theorem predictive_perfect (μ : Law E) (x : (i : I) → E → X i) :
    HasPerfect (μ.predictive x) μ ↔ HasPerfect x μ :=
  (perfect_private (x := μ.predictive x) μ.push_id (μ.predictive_local x)
    (μ.predictive_total x).ge).symm

end Rati.Condensation.Law
