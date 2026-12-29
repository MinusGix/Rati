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

/-- On each fibre choose the uniform law, independently of the
original probabilities. Only the mixture weights vary. -/
theorem flat_fibres (q : E → I) :
    ∃ (K : Type) (_ : Fintype K) (A : K → Type) (_ : ∀ k, Fintype (A k))
      (ρ : ∀ k, Law (A k)) (e : (Σ k, A k) ≃ E),
      (∀ a b, (q ∘ e) a = (q ∘ e) b ↔ a.1 = b.1) ∧
      ∀ μ : Law E, Function.FactorsThrough μ.p q →
        ∃ w : Law K, (w.compound ρ).Push μ e := by
  classical
  let g := rangeFactorization q
  let A := fun j => {w // g w = j}
  have nonempty (j : range q) : Nonempty (A j) := by
    obtain ⟨w,hw⟩ := j.property
    exact ⟨⟨w,Subtype.ext hw⟩⟩
  let ρ : ∀ j, Law (A j) := fun j =>
    ⟨ProbDist.uniform,fun w => by rw [ProbDist.uniform_apply]; positivity⟩
  let e : (Σ j, A j) ≃ E := Equiv.sigmaFiberEquiv g
  have same (a b : Σ j, A j) : (q ∘ e) a = (q ∘ e) b ↔ a.1 = b.1 := by
    rw [← a.2.property,← b.2.property]
    exact ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
  refine ⟨range q,inferInstance,A,inferInstance,ρ,e,same,fun μ h => ?_⟩
  obtain ⟨weights,hweights⟩ := μ.to_range q
  refine ⟨weights,?_⟩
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

omit [Fintype B] in
/-- Solve a problem separately on each level. Both the conditional
entropy and the mean loss tests pass to every mixture that is
uniform on each level. -/
theorem assemble {J : Type} (q : E → I) (hit : E → B → Prop) (price : E → ℝ)
    (fee : ℝ) (d : J → E → B → ℝ) (budget : J → E → ℝ)
    (solve : ∀ {A : Type} [Fintype A] (ρ : Law A) (z : A → E) (i : I),
      (∀ a, q (z a) = i) →
      ∃ s : A → B, (∀ a, hit (z a) (s a)) ∧
        ρ.H s ≤ ρ.p.expect (price ∘ z) + fee ∧
        ∀ j, ρ.p.expect (fun a => d j (z a) (s a)) ≤ ρ.p.expect (budget j ∘ z)) :
    ∃ s : E → B, (∀ w, hit w (s w)) ∧
      ∀ μ : Law E, Function.FactorsThrough μ.p q →
        μ.given s q ≤ μ.p.expect price + fee ∧
        ∀ j, μ.p.expect (fun w => d j w (s w)) ≤ μ.p.expect (budget j) := by
  obtain ⟨K,_,A,_,ρ,e,same,mix⟩ := flat_fibres q
  have layer (j : K) : ∃ s : A j → B, (∀ a, hit (e ⟨j,a⟩) (s a)) ∧
      (ρ j).H s ≤ (ρ j).p.expect (fun a => price (e ⟨j,a⟩)) + fee ∧
      ∀ i, (ρ j).p.expect (fun a => d i (e ⟨j,a⟩) (s a)) ≤
        (ρ j).p.expect (fun a => budget i (e ⟨j,a⟩)) := by
    obtain ⟨a⟩ := (ρ j).nonempty
    exact solve (ρ j) (fun w => e ⟨j,w⟩) (q (e ⟨j,a⟩))
      (fun w => (same ⟨j,w⟩ ⟨j,a⟩).mpr rfl)
  choose s valid cost loss using layer
  let f : E → B := (fun z : Σ k, A k => s z.1 z.2) ∘ e.symm
  have hev (j) (a : A j) : f (e ⟨j,a⟩) = s j a := by
    unfold f
    rw [Function.comp_apply,e.symm_apply_apply]
  refine ⟨f,?_,fun μ h => ?_⟩
  · intro w
    obtain ⟨⟨j,a⟩,rfl⟩ := e.surjective w
    rw [hev]
    exact valid j a
  obtain ⟨weights,push⟩ := mix μ h
  have avg (l : E → ℝ) : μ.p.expect l =
      weights.p.expect (fun j => (ρ j).p.expect (fun a => l (e ⟨j,a⟩))) := by
    exact (push.expect l).symm.trans (weights.compound_expect ρ (l ∘ e))
  constructor
  · rw [← push.given f q, (weights.compound ρ).given_congr _ same, weights.compound_given,avg]
    simp only [Function.comp_apply,hev]
    exact (weights.p.expect_mono cost).trans_eq (by
      rw [ProbDist.expect_add,ProbDist.expect_const])
  intro j
  rw [avg,avg (budget j)]
  simp only [hev]
  exact weights.p.expect_mono (fun i => loss i j)

theorem by_layer (q : E → I) (ν : ProbDist B ℝ) (hit : E → B → Prop)
    (positive : ∀ w, 0 < chance ν hit w) :
    ∃ s : E → B, (∀ w, hit w (s w)) ∧
      ∀ μ : Law E, Function.FactorsThrough μ.p q →
        μ.given s q ≤ μ.p.expect (fun w => -log (chance ν hit w)) + overhead (Fintype.card B) := by
  obtain ⟨s,h,c⟩ := assemble q hit (fun w => -log (chance ν hit w))
    (overhead (Fintype.card B)) (J:=Empty) (fun _ _ _ => 0) (fun _ _ => 0) (by
      intro A _ ρ z _ _
      obtain ⟨t,g,b⟩ := choose ρ ν (fun w => hit (z w)) (fun w => positive (z w))
      exact ⟨t,g,b,fun j => nomatch j⟩)
  exact ⟨s,h,fun μ p => (c μ p).1⟩

end Rati.Condensation.Cover
