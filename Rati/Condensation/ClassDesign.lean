/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DependentDesign
import Rati.Condensation.HistogramCompetitor
import Rati.Condensation.BudgetProfiles
import Rati.Condensation.ReportEntropy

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

def profileBill (D : Type) [Fintype D] (b : ProbDist E ℝ → Option Bool → ℝ)
    (i : Option Bool) (w : Sample E n) :=
  n * b (Law.empirical w) i + publicationCost (Fintype.card E) (Fintype.card D) n

def grossBill (D : Type) [Fintype D] (x : Bool → E → X)
    (b : ProbDist E ℝ → Option Bool → ℝ) (i : Option Bool) (w : Sample E n) :=
  n * (b (Law.empirical w) i + profileBase x (Law.empirical w) i) +
    publicationCost (Fintype.card E) (Fintype.card D) n

variable [Nonempty D]

def designBill (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (w : Sample E n) :=
  n * designPrice x K t (Law.empirical w) + publicationCost (Fintype.card E) (Fintype.card D) n

theorem class_gross (x : Bool → E → X) (K : Channel E D ℝ)
    (b : ProbDist E ℝ → Option Bool → ℝ) (ok : ∀ P, b P ∈ profiles x K t P)
    (ρ : Law A) (z : A → Sample E n) (j : Injective z)
    (same : ∀ a b, counts n (z a) = counts n (z b)) :
    ∃ (f : A → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      (∀ l, K.SafeTest t l → ρ.p.expect (queryLoss (position n) (uncurry z) f R l) ≤ 0) ∧
      ∀ i, grossCost ρ (fun j => words n x j ∘ z) f i ≤
        ρ.p.expect (grossBill D x b i ∘ z) := by
  obtain ⟨F,_,κ,p,u,h,e,k⟩ := fibre ρ z same
  let y := fun i => x i ∘ p
  let L := onStates K p
  have size := Fintype.card_le_of_injective p p.injective
  obtain ⟨w⟩ := ρ.nonempty
  let P := Law.empirical (z w)
  have s : b P ∈ Budgets κ y L t := ok P κ p (k w)
  obtain ⟨f,R,r,c⟩ := dependent_gross h s size (⟨z,j⟩ : A ↪ Sample E n)
  refine ⟨f,R,fun l b => ?_,?_⟩
  · rw [← e]
    exact (query_iff h.position f R L t).mpr r (l ∘ p) (fun w => b (p w))
  intro i
  have eq : (fun i => words n x i ∘ z) = fun i => words n y i ∘ u := by rw [← e]; rfl
  rw [eq]
  refine (c i).trans_eq ?_
  refine ((ρ.p.expect_congr fun a => ?_).trans (ρ.p.expect_const _)).symm
  have e' : Law.empirical (z a) = P := ProbDist.ext ((k a).symm.trans (k w))
  simp only [comp_apply,grossBill,e',profileBase_mass x κ p (P := P) (k w),y]

theorem class_budgets [Finite X] (x : Bool → E → X) (K : Channel E D ℝ)
    (b : ProbDist E ℝ → Option Bool → ℝ) (ok : ∀ P, b P ∈ profiles x K t P)
    (ρ : Law A) (z : A → Sample E n) (j : Injective z)
    (same : ∀ a b, counts n (z a) = counts n (z b)) :
    ∃ (f : A → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      (∀ l, K.SafeTest t l → ρ.p.expect (queryLoss (position n) (uncurry z) f R l) ≤ 0) ∧
      ∀ {μ : Law E} {m : ℝ}, 0 < m → Part (μ.iid n) ρ z m →
        ∀ i, account (sharedCosts ρ (fun j => words n x j ∘ z) f) i ≤
          ρ.p.expect (profileBill D b i ∘ z) - log m := by
  obtain ⟨F,_,κ,p,u,h,e,k⟩ := fibre ρ z same
  let y := fun i => x i ∘ p
  let L := onStates K p
  have size := Fintype.card_le_of_injective p p.injective
  obtain ⟨w⟩ := ρ.nonempty
  let P := Law.empirical (z w)
  have s : b P ∈ Budgets κ y L t := ok P κ p (k w)
  obtain ⟨f,R,r,c⟩ := dependent_budgets h s size (⟨z,j⟩ : A ↪ Sample E n)
  refine ⟨f,R,fun l b => ?_,?_⟩
  · rw [← e]
    exact (query_iff h.position f R L t).mpr r (l ∘ p) (fun w => b (p w))
  intro μ m v part i
  have mean : ρ.p.expect (profileBill D b i ∘ z) = n * b P i +
      publicationCost (Fintype.card E) (Fintype.card D) n := by
    refine (ρ.p.expect_congr (fun a => ?_)).trans (ρ.p.expect_const _)
    have e' : Law.empirical (z a) = P := ProbDist.ext ((k a).symm.trans (k w))
    simp only [comp_apply,profileBill,e']
  rw [mean]
  have eq : (fun i => words n x i ∘ z) = fun i => words n y i ∘ u := by rw [← e]; rfl
  rw [eq]
  refine c _ ?_ i
  refine ⟨fun i => ?_,?_⟩
  · have w := empirical_baseline h e part v (x i)
    rw [← e] at w
    exact w
  have w := empirical_baseline h e part v (reports x)
  rw [← e] at w
  exact w.trans_eq (ρ.H_congr fun l r => word_pair_iff n (y false) (y true) (u l) (u r))

theorem class_design [Finite X] (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (ρ : Law A) (z : A → Sample E n) (j : Injective z)
    (same : ∀ a b, counts n (z a) = counts n (z b)) :
    ∃ (f : A → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      (∀ l, K.SafeTest t l → ρ.p.expect (queryLoss (position n) (uncurry z) f R l) ≤ 0) ∧
      ∀ {μ : Law E} {m : ℝ}, 0 < m → Part (μ.iid n) ρ z m →
        objective ρ (fun i => words n x i ∘ z) f ≤
          ρ.p.expect (designBill x K t ∘ z) - log m := by
  obtain ⟨f,R,r,c⟩ := class_budgets x K _ (uniform_profile x K a) ρ z j same
  refine ⟨f,R,r,?_⟩
  intro μ m u part
  rw [objective_eq_maxExcess,← account_le]
  exact fun i => c u part i

end Rati.Condensation.TwoReader.Histogram
