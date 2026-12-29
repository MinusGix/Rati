/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DependentDesign
import Rati.Condensation.HistogramCompetitor

/-!
# The reference experiment on one histogram

Choose both the table and the readout before specifying a source
law. The cost comparison applies to every iid law containing
the class with positive weight. The reference tests use the
actual state of the selected position.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E A D X F : Type} [Fintype E] [Fintype A] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {ρ : Law A} {z : A → Sample E n}
    {x : Bool → E → X} {K : Channel E D ℝ} {t : ℝ}

variable [Nonempty D]

def designBill (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (w : Sample E n) :=
  n * designPrice x K t (Law.empirical w) + publicationCost (Fintype.card E) (Fintype.card D) n

theorem class_design [Finite X] (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (ρ : Law A) (z : A → Sample E n) (j : Injective z)
    (same : ∀ a b, counts n (z a) = counts n (z b)) :
    ∃ (f : A → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      (∀ l, K.SafeTest t l → ρ.p.expect (queryLoss (position n) (uncurry z) f R l) ≤ 0) ∧
      ∀ {μ : Law E} {m : ℝ}, 0 < m → Part (μ.iid n) ρ z m →
        objective ρ (fun i => words n x i ∘ z) f ≤
          ρ.p.expect (designBill x K t ∘ z) - log m := by
  obtain ⟨F,_,κ,p,u,h,e,k⟩ := fibre ρ z same
  let y := fun i => x i ∘ p
  let L := onStates K p
  have size := Fintype.card_le_of_injective p p.injective
  obtain ⟨f,R,r,c⟩ := dependent_design h (least_price κ y L a).1 size (⟨z,j⟩ : A ↪ Sample E n)
  refine ⟨f,R,fun l b => ?_,?_⟩
  · rw [← e]
    exact (query_iff h.position f R L t).mpr r (l ∘ p) (fun w => b (p w))
  intro μ m v b
  have mean : ρ.p.expect (designBill x K t ∘ z) = n * minimumPrice κ y L t +
      publicationCost (Fintype.card E) (Fintype.card D) n := by
    refine (ρ.p.expect_congr (fun w => ?_)).trans (ρ.p.expect_const _)
    exact congrArg (fun c => n * c + publicationCost (Fintype.card E) (Fintype.card D) n)
      (design_mass x K t κ p (k w))
  rw [mean]
  have eq : (fun i => words n x i ∘ z) = fun i => words n y i ∘ u := by rw [← e]; rfl
  rw [eq]
  apply c
  refine ⟨fun i => ?_,?_⟩
  · have w := empirical_baseline h e b v (x i)
    rw [← e] at w
    exact w
  have w := empirical_baseline h e b v (reports x)
  rw [← e] at w
  exact w.trans_eq (ρ.H_congr fun l r => word_pair_iff n (y false) (y true) (u l) (u r))

end Rati.Condensation.TwoReader.Histogram
