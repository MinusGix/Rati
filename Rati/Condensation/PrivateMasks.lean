/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrivateExtension

/-!
# Independent private draws characterize refinement at fixed total correlation
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E F : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype F]
  {X Y K : I → Type} [∀ i, Fintype (K i)]
  {μ : Law E} {ν : Law F} {p : F → E}
  {x : (i : I) → E → X i} {y : (i : I) → F → Y i}
  {κ : ∀ i, Law (K i)} {r : (i : I) → E → K i → Y i}

/-- Give every reader a fresh copy of the entire table of seeds.
Reader i uses coordinate i and ignores the rest. -/
theorem LocalDraws.common (d : LocalDraws μ x ν p y κ r) :
    LocalDraws μ x ν p y (fun _ => piLaw κ) (fun i w u => r i w (u i)) := by
  refine ⟨d.push,d.reads,?_,fun i w k => d.supported i w (k i),?_⟩
  · exact fun i _ _ h => funext fun u => congrFun (d.uses i h) (u i)
  intro i w v e
  exact ((piLaw_at κ i).mass (r i w) _).trans (d.row i w v e)

/-- Every reader has the same menu of independent private draws. -/
def withMask {U : Type} (x : (i : I) → E → X i) (i : I) (w : E × (I → U)) :=
  (x i w.1,w.2 i)

theorem withMask_total {U : Type} [Fintype U] (μ : Law E) (x : (i : I) → E → X i)
    (α : Law U) :
    (μ.prod (piLaw (fun _ : I => α))).totalCorrelation (withMask x) = μ.totalCorrelation x :=
  totalCorrelation_privateView (fun _ => α) μ x

/-- An information-preserving refinement can be realized from independent
private masks, with no change in any excess or any shared decision. The
projection of the simulated experiment agrees on all the original readings.
The last independent draw is hidden from the readers. -/
theorem private_masks_iff (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) :
    ν.totalCorrelation y = μ.totalCorrelation x ↔
      ∃ (U T : Type) (_ : Fintype U) (_ : Fintype T) (α : Law U) (τ : Law T)
        (draw : (E × (I → U)) × T → F),
        PrivateExtension ((μ.prod (piLaw (fun _ : I => α))).prod τ)
          (fun i => withMask x i ∘ Prod.fst) ν y draw ∧
        ∀ w i, x i (p (draw w)) = x i w.1.1 := by
  constructor
  · intro eq
    obtain ⟨K,_,κ,r,d⟩ := local_draws push reads
    let α := piLaw κ
    let z : (i : I) → E × (I → (∀ j, K j)) → Y i := fun i a => r i a.1 (a.2 i i)
    have same : (μ.prod (piLaw (fun _ : I => α))).SameLaw (readings z) ν (readings y) :=
      d.common.exact_iff.mpr eq.le
    obtain ⟨T,_,τ,draw,model,hit⟩ := privateExtension_of_local (z := withMask x)
      (fun i => d.common.local_read i) same ((withMask_total μ x α).trans eq.symm).le
    refine ⟨_,T,inferInstance,inferInstance,α,τ,draw,model,fun w i => ?_⟩
    exact (d.common.coarse w.1 (draw w) i (hit w i).symm).symm
  rintro ⟨U,T,_,_,α,τ,draw,h,_⟩
  rw [← h.total,(prod_fst _ τ).totalCorrelation,withMask_total]

/-- Optimizing over all independent masks already covers all finite
refinements with no added total correlation. Each fixed refinement is
dominated by some single law used independently by every reader. -/
theorem common_mask_le (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))
    (same : ν.totalCorrelation y ≤ μ.totalCorrelation x) :
    ∃ (U : Type) (_ : Fintype U) (α : Law U),
      (μ.prod (piLaw (fun _ : I => α))).bestExcess (withMask x) ≤ ν.bestExcess y := by
  obtain ⟨U,T,_,_,α,τ,draw,h,_⟩ :=
    (private_masks_iff push reads).mp (same.antisymm (totalCorrelation_le push reads))
  refine ⟨U,inferInstance,α,?_⟩
  rw [← (prod_fst _ τ).bestExcess]
  exact bestExcess_of_totalCorrelation h.push h.reads h.same

end Rati.Condensation.Law

namespace Rati.Condensation.TwoReader
open Law

theorem info_eq_totalCorrelation {E X : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) :
    info μ x = μ.totalCorrelation x := by
  rw [info,μ.joint_readings,totalCorrelation,Fintype.sum_bool,add_comm]

end Rati.Condensation.TwoReader
