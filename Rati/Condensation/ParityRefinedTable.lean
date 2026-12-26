/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRefinedValue
import Rati.Condensation.SavingRefinement
import Rati.Condensation.WordDensity

/-!
# Exact cell probabilities on arbitrary refined reports
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

/-- Forgetting local detail while retaining both bits stays in the same class. -/
theorem Experiment.coarsen {Z : Type} (e : Experiment n μ x b)
    {z : Bool → E → Z} (small : ∀ i, Function.FactorsThrough (z i) (x i))
    (keep : ∀ i, Function.FactorsThrough (Words.read i ∘ b) (z i)) :
    Experiment n μ z b :=
  ⟨e.push,keep,(info_of_refinement (x := z) (y := x) μ.push_id small).trans e.same⟩

theorem Experiment.rectangle (e : Experiment n μ x b) (w v : E) :
    ∃ a, x false a = x false w ∧ x true a = x true v := by
  obtain ⟨_,_,_,_,_,_,proj,q,h⟩ := e.model
  obtain ⟨l,rfl⟩ := h.lift.surjective w
  obtain ⟨r,rfl⟩ := h.lift.surjective v
  obtain ⟨t,ht⟩ := h.push.surjective ((proj l).1,(proj r).2)
  exact ⟨q t,h.reports false (by simp [ht,Masks.obs]),h.reports true (by simp [ht,Masks.obs])⟩

theorem fair (n : Noise) (i j : Bool) : (square n).mass (Words.read i) j = 1/2 := by
  cases i <;> cases j <;>
    norm_num [mass,Words.read,square,cell,Fintype.sum_prod_type,Fintype.sum_bool] <;> ring

private theorem pair_mass (μ : Law E) (x : Bool → E → X) (w : E) :
    μ.mass (readings x) (readings x w) = μ.mass (reports x) (reports x w) := by
  apply Law.mass_congr
  intro v
  simp [funext_iff,readings,reports,Bool.forall_bool]

/-- Every occupied row meets every occupied column. Their joint mass is
the product of the marginal masses times the original likelihood ratio. -/
theorem Experiment.density (e : Experiment n μ x b) (w v : E) :
    μ.mass (reports x) (x false w,x true v) =
      μ.mass (x false) (x false w) * μ.mass (x true) (x true v) *
        (4 * cell n (b w).1 (b v).2) := by
  obtain ⟨a,l,r⟩ := e.rectangle w v
  have u : (b a).1 = (b w).1 := e.reads false l
  have t : (b a).2 = (b v).2 := e.reads true r
  obtain ⟨_,_,_,_,d⟩ := local_draws e.push e.reads
  have h := d.weight a
  have same := d.exact_iff.mpr e.total.le (readings x a)
  rw [same,pair_mass,pair_mass,Fintype.prod_bool,fair,fair,
    show reports Words.read = id from rfl,(square n).push_id] at h
  rw [← l,← r,← u,← t]
  change μ.mass (reports x) (reports x a) = _
  rw [h]
  change cell n (b a).1 (b a).2 * _ = _
  ring

/-- A pair of local maps to two fair axes automatically has the
canonical joint distribution once the marginals match. -/
theorem Experiment.table {Z : Type} [Fintype Z] (e : Experiment n μ x b)
    (axes : Bool → Axis Z) {z : Bool → E → Z}
    (small : ∀ i, Function.FactorsThrough (z i) (x i))
    (keep : ∀ i w, (axes i).bit (z i w) = Words.read i (b w))
    (law : ∀ i, μ.Push (axes i).marginal (z i)) :
    μ.Push (Axis.table n (axes false) (axes true)) (reports z) := by
  have hz := e.coarsen small (fun i w v eq => (keep i w).symm.trans
    ((congrArg (axes i).bit eq).trans (keep i v)))
  rintro ⟨l,r⟩
  obtain ⟨w,rfl⟩ := (law false).surjective l
  obtain ⟨v,rfl⟩ := (law true).surjective r
  rw [hz.density,law,law,Axis.table_apply,keep,keep]
  rfl

end Rati.Condensation.NoisyParity.Refined
