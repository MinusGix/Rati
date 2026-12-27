/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ChannelProjection
import Rati.Learning.Extraction

/-!
# An independent part of the state seen by neither reader

The channel on the product may depend on both coordinates.
Averaging over the second gives the visible experiment. The
remaining charge is precisely the conditional information used
in the learning library's extraction theorem.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E Z D X : Type} [Fintype E] [Fintype Z] [Fintype D]
    {μ : Law E} {ρ : Law Z} {x : Bool → E → X} {a : ℝ}

theorem average_fst (μ : Law E) (ρ : Law Z) (K : Channel (E × Z) D ℝ) :
    K.comp (μ.prod_fst ρ).conditional = K.marginalizePsi ρ.p := by
  classical
  ext e d
  rw [Channel.comp_apply,Channel.marginalizePsi_apply,Fintype.sum_prod_type,
    Finset.sum_eq_single e]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp [Push.conditional,Law.prod_apply,mul_div_cancel_left₀ _ (μ.pos _).ne']
  · intro y _ h
    simp [Push.conditional,h]
  simp

theorem loss_fst (μ : Law E) (ρ : Law Z) (K : Channel (E × Z) D ℝ) :
    loss (μ.prod_fst ρ) K = condMutualInfoGivenTheta μ.p ρ.p K := by
  rw [loss,average_fst,sub_eq_iff_eq_add',← joint_mutualInfo_eq_theta_add_psi_given_theta]
  rfl

/-- The second coordinate belongs to the state but neither report can see it. -/
def hidden (E : Type) (K : Channel Z D ℝ) : Channel (E × Z) D ℝ := ⟨fun w => K w.2⟩

theorem loss_hidden (μ : Law E) (ρ : Law Z) (K : Channel Z D ℝ) :
    loss (μ.prod_fst ρ) (hidden E K) = mutualInfo ρ.p K := by
  rw [loss_fst]
  exact μ.p.expect_const (mutualInfo ρ.p K)

variable [Nonempty D]

theorem price_const (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ)
    (e : ∀ y z, K y = K z) : minimumPrice μ x K 0 = singleRate μ x := by
  obtain ⟨F,i,ν,p,q,h,o⟩ := floor_attained μ x
  obtain ⟨y⟩ := μ.nonempty
  refine le_antisymm (price_exact.mpr (Dominated.exactAt
    ⟨F,Labels E,i,inferInstance,ν,p,q,h,o.le,⟨fun _ => K y⟩,?_⟩))
    (floor_le (least_price μ x K (le_refl 0)).1)
  ext z d
  rw [Channel.comp_apply]
  simp only [← Finset.sum_mul,ProbDist.sum_eq_one,one_mul,e y z]

theorem product_price (μ : Law E) (ρ : Law Z) (x : Bool → E → X)
    (K : Channel (E × Z) D ℝ) :
    minimumPrice (μ.prod ρ) (fun i => x i ∘ Prod.fst) K 0 =
      minimumPrice μ x (K.marginalizePsi ρ.p) 0 + condMutualInfoGivenTheta μ.p ρ.p K := by
  rw [projection_cost x (μ.prod_fst ρ),loss_fst,average_fst]

theorem hidden_price (μ : Law E) (ρ : Law Z) (x : Bool → E → X) (K : Channel Z D ℝ) :
    minimumPrice (μ.prod ρ) (fun i => x i ∘ Prod.fst) (hidden E K) 0 =
      singleRate μ x + mutualInfo ρ.p K := by
  rw [projection_cost x (μ.prod_fst ρ),loss_hidden,average_fst]
  exact congrArg (· + _) (price_const _ _ _ (fun _ _ => rfl))

/-- The optimal tolerated error can be handled on the hidden
alphabet alone, without conditioning on the visible state. -/
theorem hidden_tolerance (μ : Law E) (ρ : Law Z) (x : Bool → E → X) (K : Channel Z D ℝ)
    (b : 0 ≤ a) :
    IsLeast {v | ∃ L : Channel Z D ℝ, (∀ z, tvDist (K z) (L z) ≤ a) ∧
      v = singleRate μ x + mutualInfo ρ.p L}
        (minimumPrice (μ.prod ρ) (fun i => x i ∘ Prod.fst) (hidden E K) a) := by
  let P := minimumPrice (D := D) (μ.prod ρ) (fun i => x i ∘ Prod.fst)
  have m := least_price (μ.prod ρ) (fun i => x i ∘ Prod.fst) (hidden E K) b
  have lower (L : Channel Z D ℝ) (l : ∀ z, tvDist (K z) (L z) ≤ a) :
      P (hidden E K) a ≤ singleRate μ x + mutualInfo ρ.p L :=
    (m.2 (region_iff_exact.mpr ⟨hidden E L,price_exact.mp le_rfl,fun w => l w.2⟩)).trans_eq
      (hidden_price μ ρ x L)
  refine ⟨?_,?_⟩
  · obtain ⟨Q,h,u⟩ := Region.realize m.1
    let f := fun y => mutualInfo ρ.p (Q.sliceTheta y)
    obtain ⟨e,_,c⟩ := Finset.exists_min_image Finset.univ f
      (Finset.univ_nonempty_iff.mpr μ.nonempty)
    have r : f e ≤ condMutualInfoGivenTheta μ.p ρ.p Q :=
      (μ.p.expect_const (f e)).symm.trans_le (μ.p.expect_mono fun z => c z (Finset.mem_univ _))
    have j := projection_bound x (μ.prod_fst ρ) Q
    rw [loss_fst] at j
    refine ⟨Q.sliceTheta e,fun z => u (e,z),le_antisymm (lower _ fun z => u (e,z)) ?_⟩
    exact (add_le_add le_rfl r).trans (j.trans (price_exact.mpr h))
  rintro _ ⟨L,l,rfl⟩
  exact lower L l

end Rati.Condensation.TwoReader.Experiment
