/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.GrossDesign
import Rati.Condensation.SourceMixture

/-!
# Two concave functions from a weighted archive

The weighted cost before subtracting the original entropy is
concave in the source law. So is its difference from the entropy
of the source. This sandwiches the gain from learning any tag
between zero and the information it contains about the source.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment CountSimulation

variable {E X D J : Type} [Fintype E] [Fintype D] [Fintype J]
    {A : J → Type} [∀ j, Fintype (A j)] {τ : Law J} {κ : ∀ j, Law (A j)}
    {p : ∀ j, A j → E} {μ : Law E} {K : Channel E D ℝ} {t : ℝ}
    {x : Bool → E → X} {b : J → Option Bool → ℝ}

def grossPrice (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (w : ProbDist (Option Bool) ℝ) :=
  weightedPrice μ x K t w + w.expect (accountBase μ x)

variable [Nonempty D]

theorem mixed_gross (mix : (τ.compound κ).Push μ (fun a => p a.1 a.2))
    (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) (w : ProbDist (Option Bool) ℝ) :
    let v := fun j => grossPrice (κ j) (fun i => x i ∘ p j) (onStates K (p j)) t w
    τ.p.expect v ≤ grossPrice μ x K t w ∧
      grossPrice μ x K t w - μ.H id ≤ τ.p.expect (fun j => v j - (κ j).H (p j)) := by
  classical
  intro v
  constructor
  · obtain ⟨l,g,h⟩ := gross_tangent μ x K a w
    have d (j) : v j ≤ (κ j).p.expect (l ∘ p j) := by
      let P := (κ j).p.map (p j)
      have e : (κ j).mass (p j) = P.prob := by
        funext u
        simp [P,Law.mass,ProbDist.map_apply]
      rw [expect_mass _ _ e]
      exact (gross_mass x K t w _ _ e).symm.trans_le (h P)
    refine (τ.p.expect_mono d).trans_eq ?_
    exact (τ.compound_expect κ (l ∘ fun a => p a.1 a.2)).symm.trans
      ((mix.expect l).trans (g.trans (gross_positive μ x K t w)))
  choose b c k using fun j => (least_weighted (κ j) (fun i => x i ∘ p j)
    (onStates K (p j)) a w).1
  have d := Experiment.weighted_le a (mixed_budgets mix c) w
  rw [expect_sub,expect_add,expect_const,expect_swap] at d
  simp only [expect_sub,expect_add,expect_const,k] at d
  unfold grossPrice
  unfold v grossPrice
  rw [expect_sub,expect_add]
  linarith only [d]

/-- Both the gross price and the source entropy less that price
are concave. The mixture and every component can have zeros. -/
theorem gross_jensen (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) (q : ProbDist J ℝ) (P : J → ProbDist E ℝ) :
    let U := weightedGross x K t w
    let H := fun p : ProbDist E ℝ => Weighted.entropy p.prob id
    q.expect (fun j => U (P j)) ≤ U (q.bind P) ∧
      q.expect (fun j => H (P j) - U (P j)) ≤ H (q.bind P) - U (q.bind P) := by
  classical
  intro U H
  obtain ⟨I,_,τ,r,hr⟩ := realize q
  choose B iB ρ z e using fun i => realize (P (r i))
  let u := fun b : Σ i, B i => z b.1 b.2
  let F := range u
  let φ : F → E := Subtype.val
  let g := rangeFactorization u
  obtain ⟨ν,h⟩ := (τ.compound ρ).to_range u
  have law : ν.mass φ = (q.bind P).prob := by
    funext y
    rw [← h.mass,compound_mass,bind_apply]
    have hj : τ.p.expect ((fun i => (P i) y) ∘ r) = q.expect (fun i => (P i) y) :=
      expect_mass τ r hr _
    refine Eq.trans ?_ hj
    exact τ.p.expect_congr (fun i => congrFun (e i) y)
  let y := fun k => x k ∘ φ
  let L := onStates K φ
  let p := fun i (b : B i) => g ⟨i,b⟩
  have eq : U (q.bind P) = grossPrice ν y L t w := gross_mass x K t w ν φ law
  have hg (i) : U (P (r i)) = grossPrice (ρ i) (fun k => y k ∘ p i)
      (onStates L (p i)) t w := gross_mass x K t w _ _ (e i)
  have ent : H (q.bind P) = ν.H id := (Weighted.entropy_eq (congrFun law) id).trans
    (ν.H_congr fun _ _ => Subtype.val_injective.eq_iff)
  have he (i) : H (P (r i)) = (ρ i).H (p i) :=
    (Weighted.entropy_eq (congrFun (e i)) id).trans
      ((ρ i).H_congr fun a b => (Subtype.val_injective.eq_iff (a := p i a) (b := p i b)))
  have g' : (τ.compound ρ).Push ν (fun j => p j.1 j.2) := h
  have k := mixed_gross (p := p) g' y L a w
  rw [← expect_mass τ r hr,← expect_mass τ r hr,eq,ent]
  simp only [comp_def,hg,he]
  refine ⟨k.1,?_⟩
  have d := k.2
  rw [expect_sub] at d ⊢
  rw [← neg_le_neg_iff,neg_sub,neg_sub]
  exact d

end Rati.Condensation.TwoReader.Histogram
