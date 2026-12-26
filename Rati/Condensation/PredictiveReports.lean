/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalInformation
import Rati.Condensation.PrivateMasks

/-!
# The coarsest local reports retaining total correlation
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {X Y : I → Type}
  (μ : Law E) {x : (i : I) → E → X i} {y : (i : I) → E → Y i}

/-- Reader i's conditional distribution for the joint reports of
all the other readers. Two reports merge if they agree on every
predictive probability. -/
def predictive (x : (i : I) → E → X i) (i : I) (w : E) :=
  μ.posterior (block x (Finset.univ.erase i)) (x i) (x i w)

theorem predictive_local (x : (i : I) → E → X i) (i : I) :
    Function.FactorsThrough (μ.predictive x i) (x i) :=
  fun _ _ h => congrArg (μ.posterior _ (x i)) h

variable (reads : ∀ i, Function.FactorsThrough (x i) (y i))
include reads

theorem localLoss_zero_iff (i : I) :
    μ.localLoss x y i = 0 ↔ Function.FactorsThrough (μ.predictive y i) (x i) := by
  rw [localLoss,sub_eq_zero,eq_comm]
  constructor
  · intro eq w v h
    have a := (μ.given_eq_iff_posterior _ (reads i)).mp eq
    funext b
    rw [predictive,predictive,a,a,h]
  intro h
  exact μ.given_eq_of_read _ (reads i) fun b _ _ e => congrFun (h e) b

/-- A simultaneous coarsening retains the total correlation precisely
when each new report can still make its original prediction. -/
theorem totalCorrelation_eq_iff_predictive :
    μ.totalCorrelation y = μ.totalCorrelation x ↔
      ∀ i, Function.FactorsThrough (μ.predictive y i) (x i) := by
  constructor
  · intro eq i
    apply (μ.localLoss_zero_iff reads i).mp
    refine (μ.localLoss_le reads i |>.trans ?_).antisymm (μ.localLoss_nonneg reads i)
    rw [eq,sub_self]
  intro h
  have upper := μ.gain_le_sum_localLoss reads
  have zero (i) := (μ.localLoss_zero_iff reads i).mpr (h i)
  simp only [zero,Finset.sum_const_zero,sub_nonpos] at upper
  exact upper.antisymm (totalCorrelation_le (x := x) μ.push_id reads)

omit reads in
theorem predictive_total (x : (i : I) → E → X i) :
    μ.totalCorrelation (μ.predictive x) = μ.totalCorrelation x :=
  ((μ.totalCorrelation_eq_iff_predictive (μ.predictive_local x)).mpr
    (fun _ _ _ h => h)).symm

/-- Refining without adding total correlation leaves each predictive
partition unchanged, even though its probability vectors live on a
different alphabet. This also proves idempotence up to relabeling. -/
theorem predictive_stable (same : μ.totalCorrelation y = μ.totalCorrelation x)
    (i : I) (w v : E) :
    μ.predictive y i w = μ.predictive y i v ↔ μ.predictive x i w = μ.predictive x i v := by
  have a := (μ.totalCorrelation_eq_iff_predictive reads).mp same
  have b (j) : Function.FactorsThrough (μ.predictive x j) (y j) :=
    fun _ _ e => μ.predictive_local x j (reads j e)
  exact ⟨fun h => (μ.totalCorrelation_eq_iff_predictive a).mp
      (same.symm.trans (μ.predictive_total y).symm) i h,
    fun h => (μ.totalCorrelation_eq_iff_predictive b).mp
      (same.trans (μ.predictive_total x).symm) i h⟩

omit reads in
/-- The predictive reports and the old ones are related by independent
local simulation in the reverse direction. The criterion here is
entirely pointwise. -/
theorem predictive_iff_simulation {z : (i : I) → E → Y i}
    (retains : ∀ i, Function.FactorsThrough (z i) (x i)) :
    (∀ i, Function.FactorsThrough (μ.predictive x i) (z i)) ↔
      ∃ (U T : Type) (_ : Fintype U) (_ : Fintype T) (α : Law U) (τ : Law T)
        (draw : (E × (I → U)) × T → E),
        PrivateExtension ((μ.prod (piLaw (fun _ : I => α))).prod τ)
          (fun i => withMask z i ∘ Prod.fst) μ x draw ∧
        ∀ w i, z i (draw w) = z i w.1.1 :=
  (μ.totalCorrelation_eq_iff_predictive retains).symm.trans
    (private_masks_iff (x := z) (y := x) μ.push_id retains)

end Rati.Condensation.Law
