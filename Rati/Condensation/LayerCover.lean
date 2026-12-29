/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.GreedyCover
import Rati.Condensation.MixtureEntropy

/-!
# One cover for every law uniform within layers

Choose a compatible low-entropy record separately on each
nonempty layer. Its conditional entropy bound holds for every
mixture of the layers, without knowing their probabilities.
-/

noncomputable section
namespace Rati.Condensation.Cover
open Real Set Rati.Learning

variable {E I B : Type} [Fintype E] [Fintype B]

private theorem flat (μ : Law E) (q : E → I) [DecidableEq I]
    (h : Function.FactorsThrough μ.p q) (x : E) :
    μ.mass q (q x) = Fintype.card {w // q w = q x} * μ.p x := by
  rw [Fintype.card_subtype,Law.mass]
  convert Finset.sum_const (s:=Finset.univ.filter fun w => q w = q x) (μ.p x) using 1
  · rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ => by
      by_cases hw : q w = q x
      · simp [hw,h hw]
      simp [hw]
  rw [nsmul_eq_mul]

theorem by_layer (q : E → I) (ν : ProbDist B ℝ) (hit : E → B → Prop)
    (positive : ∀ w, 0 < chance ν hit w) :
    ∃ s : E → B, (∀ w, hit w (s w)) ∧
      ∀ μ : Law E, Function.FactorsThrough μ.p q →
        μ.given s q ≤ μ.p.expect (fun w => -log (chance ν hit w)) + overhead (Fintype.card B) := by
  classical
  let g := rangeFactorization q
  let A := fun j => {w // g w = j}
  have nonempty (j : range q) : Nonempty (A j) := by
    obtain ⟨w,hw⟩ := j.property
    exact ⟨⟨w,Subtype.ext hw⟩⟩
  let ρ : ∀ j, Law (A j) := fun j =>
    ⟨ProbDist.uniform,fun w => by rw [ProbDist.uniform_apply]; positivity⟩
  have layer (j) := choose (ρ j) ν (fun w => hit w.val) (fun w => positive w.val)
  choose s valid price using layer
  let f (w : E) := s (g w) ⟨w,rfl⟩
  refine ⟨f,fun w => valid (g w) ⟨w,rfl⟩,fun μ h => ?_⟩
  obtain ⟨weights,hweights⟩ := μ.to_range q
  let e : (Σ j, A j) → E := Equiv.sigmaFiberEquiv g
  have push : (weights.compound ρ).Push μ e := by
    intro x
    rw [Law.mass,Finset.sum_eq_single (⟨g x,⟨x,rfl⟩⟩ : Σ j, A j)]
    · rw [ite_eq_left (show e ⟨g x,⟨x,rfl⟩⟩ = x from rfl)]
      change weights.p (g x) * (ρ (g x)).p ⟨x,rfl⟩ = _
      have hh : Function.FactorsThrough μ.p g := fun _ _ l => h (congrArg Subtype.val l)
      rw [← hweights]
      change μ.mass g (g x) * ProbDist.uniform (R:=ℝ) (α:=A (g x)) ⟨x,rfl⟩ = _
      rw [flat μ g hh,ProbDist.uniform_apply]
      have hp : 0 < (Fintype.card (A (g x)) : ℝ) := by positivity
      change ↑(Fintype.card (A (g x))) * μ.p x * _ = _
      field_simp
    · exact fun a _ ne => ite_eq_right (fun h' => ne ((Equiv.sigmaFiberEquiv g).injective h'))
    simp
  have hev (j) (a : A j) : f (e ⟨j,a⟩) = s j a := by
    obtain ⟨w,rfl⟩ := a
    rfl
  have same (a b : Σ j, A j) : (q ∘ e) a = (q ∘ e) b ↔ a.1 = b.1 := by
    rw [← a.2.property,← b.2.property]
    exact ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
  have he : μ.p.expect (fun w => -log (chance ν hit w)) =
      (weights.compound ρ).p.expect (fun w => -log (chance ν hit (e w))) :=
    (push.expect (fun w => -log (chance ν hit w))).symm
  rw [← push.given f q, (weights.compound ρ).given_congr _ same, weights.compound_given,
    he, weights.compound_expect]
  simp only [Function.comp_apply,hev]
  exact (weights.p.expect_mono price).trans_eq (by
    rw [ProbDist.expect_add,ProbDist.expect_const]
    rfl)

end Rati.Condensation.Cover
