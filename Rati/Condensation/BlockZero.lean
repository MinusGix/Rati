/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockPinning
import Rati.Condensation.AgreementEntropy

/-!
# Zero asymptotic excess is exact one-pair perfection
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E X B : Type} [Fintype E] (μ : Law E) (x : Bool → E → X)

/-- Any description giving neither reader additional information about
the other report can be replaced by the common part. Its residual
dependence pays for the entire one-pair cost of that deterministic choice. -/
theorem common_of_no_help (s : E → B) (h : ∀ i, help μ x s i = 0) :
    objective μ x (part x Finset.univ) ≤ residualInfo μ x s := by
  let z := part x Finset.univ
  have read (i : Bool) : Function.FactorsThrough (x i) (reports x) := by
    cases i
    · exact fun _ _ e => congrArg Prod.fst e
    · exact fun _ _ e => congrArg Prod.snd e
  have same (i : Bool) : μ.given s (reports x) = μ.given s (x i) :=
    (sub_eq_zero.mp (h i)).symm
  have eq : μ.given s (reports x) = μ.given s z :=
    μ.given_part s x Finset.univ_nonempty (fun i _ => read i) (fun i _ => same i)
  have zero (i : Bool) : μ.given z (x i) = 0 :=
    (μ.given_zero_iff _ _).mpr (visible x _ (Finset.mem_univ _))
  have pos : 0 ≤ μ.given z s := sub_nonneg.mpr (μ.H_mono fun _ _ e => congrArg Prod.snd e)
  change objective μ x z ≤ _
  rw [objective,zero,zero,max_self,max_le_iff]
  refine ⟨residual_nonneg μ x s,?_⟩
  have j := joint_gap μ x s
  unfold hiddenEntropy at j
  linarith only [j,same false,same true,eq,μ.given_swap s z,pos]

theorem singleRate_nonneg : 0 ≤ singleRate μ x := by
  obtain ⟨F,_,ν,p,q,_,_,opt⟩ := singleRate_attained x μ
  exact (tension_nonneg _ _ _).trans_eq opt

theorem singleRate_le_best : singleRate μ x ≤ μ.bestExcess x := by
  obtain ⟨F,_,ν,p,B,s,_,push,_,opt⟩ := minimum μ x
  rw [raw_worst] at opt
  exact (singleRate_le x push s).trans ((tension_le _ _ _).trans_eq opt)

/-- There is no new zero at infinite block length. A vanishing limiting
rate is equivalent to a perfect code already for a single pair. -/
theorem singleRate_zero_iff : singleRate μ x = 0 ↔ HasPerfect x μ := by
  rw [← μ.bestExcess_eq_zero_iff]
  constructor
  · intro zero
    obtain ⟨F,_,ν,p,q,_,push,opt⟩ := singleRate_attained x μ
    obtain ⟨side,joint⟩ := tied_minimum x push opt
    let y := fun i => x i ∘ p
    have bound := best_le (x := x) push (raw_decodes y (part y Finset.univ))
    rw [raw_worst] at bound
    exact le_antisymm (bound.trans ((common_of_no_help ν y q (fun i =>
      (side i).trans zero)).trans_eq (joint.trans zero))) (μ.bestExcess_nonneg x)
  intro zero
  exact le_antisymm ((singleRate_le_best μ x).trans_eq zero) (singleRate_nonneg μ x)

open Filter Topology in
theorem vanishing_iff :
    Tendsto (fun n : ℕ => blockValue μ x n / n) atTop (𝓝 0) ↔ HasPerfect x μ := by
  rw [← singleRate_zero_iff]
  exact ⟨fun h => tendsto_nhds_unique (block_limit μ x) h,fun h => h ▸ block_limit μ x⟩

end Rati.Condensation.TwoReader
