/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrivateBounds
import Rati.Condensation.MaskRate

/-!
# Recover the minimal pair of reports by forecasting one reader from the other
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E D X Y : Type} [Fintype E] [Fintype D] (μ : Law E)
  {x : Bool → E → X} {y : Bool → E → Y}

/-- The whole distribution of the other report given this one. -/
def forecast (x : Bool → E → X) (i : Bool) (w : E) :=
  μ.posterior (x (!i)) (x i) (x i w)

theorem forecast_local (x : Bool → E → X) (i : Bool) :
    Function.FactorsThrough (forecast μ x i) (x i) :=
  fun _ _ h => congrArg (μ.posterior _ _) h

private theorem rest {Z : Type} (f : E → Z) (y : Bool → E → Y) (i : Bool) :
    μ.given (block y (Finset.univ.erase i)) f = μ.given (y (!i)) f := by
  unfold given
  refine congrArg (· - _) (μ.H_congr ?_)
  cases i <;> simp [block_eq]

theorem forecast_iff {Z : Type} {f : E → Z} (i : Bool) (y : Bool → E → Y)
    (h : Function.FactorsThrough f (y i)) :
    Function.FactorsThrough (forecast μ y i) f ↔
      μ.given (y (!i)) (y i) = μ.given (y (!i)) f := by
  constructor
  · exact fun k => μ.given_eq_of_read _ h fun b _ _ e => congrFun (k e) b
  intro eq w v a
  have b := (μ.given_eq_iff_posterior _ h).mp eq
  funext z
  rw [forecast,forecast,b,b,a]

theorem info_eq_iff_forecast (reads : ∀ i, Function.FactorsThrough (x i) (y i)) :
    info μ y = info μ x ↔ ∀ i, Function.FactorsThrough (forecast μ y i) (x i) := by
  rw [info_eq_totalCorrelation,info_eq_totalCorrelation,μ.totalCorrelation_eq_iff_predictive reads]
  apply forall_congr'
  intro i
  rw [← μ.localLoss_zero_iff reads,forecast_iff μ i y (reads i),localLoss,rest,rest,
    sub_eq_zero,eq_comm]

theorem forecast_info (x : Bool → E → X) : info μ (forecast μ x) = info μ x :=
  ((info_eq_iff_forecast μ (forecast_local μ x)).mpr fun _ _ _ h => h).symm

variable {μ} {ν : Law D} {p : D → E} {z : Bool → D → Y}

/-- Refinement may relabel or enlarge the alphabet. The partition
into equal forecasts is unchanged on the whole fine space. -/
theorem forecast_stable (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (z i)) (same : info ν z ≤ info μ x)
    (i : Bool) (w v : D) :
    forecast ν z i w = forecast ν z i v ↔ forecast μ x i (p w) = forecast μ x i (p v) := by
  let r := fun j => x j ∘ p
  have h : info ν z = info ν r :=
    (same.antisymm (info_of_refinement push reads)).trans (info_pull push x).symm
  have small := (info_eq_iff_forecast ν reads).mp h
  have own (j) : Function.FactorsThrough (forecast ν r j) (z j) :=
    fun _ _ e => forecast_local ν r j (reads j e)
  have eq : forecast ν z i w = forecast ν z i v ↔ forecast ν r i w = forecast ν r i v :=
    ⟨fun a => (info_eq_iff_forecast ν small).mp (h.symm.trans (forecast_info ν z).symm) i a,
      fun a => (info_eq_iff_forecast ν own).mp (h.trans (forecast_info ν r).symm) i a⟩
  have key (u) : forecast ν r i u = forecast μ x i (p u) := by
    funext b
    exact congrArg₂ (· / ·) (push.mass (fun t => (x (!i) t,x i t)) (b,x i (p u)))
      (push.mass (x i) _)
  rw [eq,key,key]

variable (μ x)

/-- Discarding every distinction irrelevant to forecasting the other
reader leaves the private optimum and the block limit unchanged. -/
theorem forecast_values :
    Private.value μ (forecast μ x) = Private.value μ x ∧
    singleRate μ (forecast μ x) = singleRate μ x ∧
    μ.bestExcess x ≤ μ.bestExcess (forecast μ x) ∧
    μ.bestExcess (forecast μ x) ≤ 3 * μ.bestExcess x := by
  have same := (forecast_info μ x).ge
  have a := Private.value_refinement (x := forecast μ x) μ.push_id (forecast_local μ x) same
  have b := singleRate_refinement μ (forecast μ x) μ.push_id (forecast_local μ x) same
  rw [info_eq_totalCorrelation,info_eq_totalCorrelation] at same
  have c := bestExcess_private (x := forecast μ x) μ.push_id (forecast_local μ x) same
  refine ⟨a.symm,b.symm,c.1,?_⟩
  norm_num at c
  exact c.2

end Rati.Condensation.TwoReader
