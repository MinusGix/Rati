/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Attainable
import Rati.Condensation.DecisionRefinement

/-!
# Observing a finer pair of reports

If finer reports share no extra mutual information, their entire
advantage for simulating a target is bounded by how much more they
jointly reveal about the underlying state. For independent private
masks this quantity vanishes, even for states hidden by the pair.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X F S Y D : Type} [Fintype E] [Fintype F] [Fintype D] [Fintype S]
    {μ : Law E} {ν : Law F} {p : F → E} (x : Bool → E → X) (h : ν.Push μ p)
    (y : Bool → F → Y)

/-- How much better the pair predicts the entire state. -/
def stateGain (_ : ν.Push μ p) (y : Bool → F → Y) : ℝ :=
  μ.given id (reports x) - ν.given p (reports y)

variable {x y}

include h in
theorem stateGain_nonneg (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) :
    0 ≤ stateGain x h y := by
  apply sub_nonneg.mpr
  apply h.refine_given id (x := reports x)
  intro a b t
  exact Prod.ext (reads false (congrArg Prod.fst t)) (reads true (congrArg Prod.snd t))

include h in
theorem stateGain_zero (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))
    (i : Function.Injective (reports x)) : stateGain x h y = 0 := by
  refine le_antisymm ?_ (stateGain_nonneg h reads)
  rw [stateGain,(μ.given_zero_iff id (reports x)).mpr (fun _ _ e => i e)]
  exact sub_le_self _ (ν.given_nonneg _ _)

omit [Fintype S] in
theorem price_refinement (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))
    (same : info ν y ≤ info μ x) (s : F → S) :
    price x h s ≤ objective ν y s + stateGain x h y := by
  let u := fun i => x i ∘ p
  have t := tension_refinement ν s reads (same.trans_eq (info_pull h _).symm)
  have a : ν.given p (reports u) = μ.given id (reports x) := h.given id (reports x)
  have e := ν.given_chain_pair p s (reports u)
  have f := ν.given_chain_pair p s (reports y)
  have l : ν.given p (fun w => (s w,reports y w)) ≤ ν.given p (fun w => (s w,reports u w)) :=
    ν.given_le _ fun _ _ z => Prod.ext (Prod.mk.inj z).1
      (Prod.ext (reads false (Prod.mk.inj (Prod.mk.inj z).2).1)
        (reads true (Prod.mk.inj (Prod.mk.inj z).2).2))
  have r : ν.given s (fun w => (p w,reports u w)) ≤ ν.given s p :=
    ν.given_le _ (fun _ _ z => congrArg Prod.fst z)
  change objective ν u s - ν.given s p ≤ _
  rw [objective_eq_tension,objective_eq_tension,stateGain,hiddenEntropy,hiddenEntropy]
  linarith only [t,a,e,f,l,r,ν.given_nonneg s (fun w => (p w,reports y w))]

theorem masked_gain {U V : Type} [Fintype U] [Fintype V]
    (μ : Law E) (x : Bool → E → X) (α : Law U) (β : Law V) :
    stateGain x (μ.prod_fst (α.prod β)) (masked x) = 0 := by
  let ρ := μ.prod (α.prod β)
  have m : ρ.given Prod.fst (reports (masked x)) =
      ρ.given Prod.fst (fun w => (reports x w.1,w.2)) := by
    apply given_congr
    rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    simp only [reports,masked,Prod.mk.injEq,Bool.false_eq_true,ite_false,ite_true,
      Sum.inl.injEq,Sum.inr.injEq]
    exact and_and_and_comm
  rw [stateGain,m,prod_given_pair]
  simp only [← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]
  exact sub_self _

end Rati.Condensation.TwoReader.Experiment
