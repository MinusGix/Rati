/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.BudgetProfiles
import Rati.Condensation.DesignEnvelope
import Rati.Condensation.EmpiricalDesign
import Rati.Learning.CountReplacement

/-!
# An upper tangent for a fixed weighting of the bills

For any reference experiment and tolerance the upward error at
a new law is bounded by one relative entropy. At empirical laws
this costs at most the support size minus one in total.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative CountSimulation
variable {E F X D : Type} [Fintype E] [Fintype F] [Fintype D]
    {μ : Law E} {ν : Law F} {x : Bool → E → X} {K : Channel E D ℝ} {t : ℝ}
    {r : Option Bool → ℝ} {w : ProbDist (Option Bool) ℝ}

def weightedRate (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (w : ProbDist (Option Bool) ℝ) (P : ProbDist E ℝ) :=
  sInf (w.expect '' profiles x K t P)

theorem weighted_mass (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (w : ProbDist (Option Bool) ℝ) (ν : Law F) (p : F → E) {P : ProbDist E ℝ}
    (e : ν.mass p = P.prob) : weightedRate x K t w P =
      weightedPrice ν (fun i => x i ∘ p) (onStates K p) t w := by
  rw [weightedRate,profiles_mass x K t ν p e,weightedPrice]

theorem weighted_positive (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ)
    (w : ProbDist (Option Bool) ℝ) (μ : Law E) :
    weightedRate x K t w μ.p = weightedPrice μ x K t w :=
  weighted_mass x K t w μ id (funext μ.push_id)

variable [Nonempty D]

theorem weighted_profile (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) :
    ∃ b : ProbDist E ℝ → Option Bool → ℝ, (∀ P, b P ∈ profiles x K t P) ∧
      ∀ P, w.expect (b P) = weightedRate x K t w P := by
  obtain ⟨b,g⟩ := best_profile x K a w.expect (by unfold expect; fun_prop)
    (fun _ _ l => w.expect_mono l)
  refine ⟨b,fun P => (g P).1,fun P => ?_⟩
  have low : IsLeast (w.expect '' profiles x K t P) (w.expect (b P)) := by
    refine ⟨⟨_,(g P).1,rfl⟩,?_⟩
    rintro _ ⟨p,u,rfl⟩
    exact (g P).2 p u
  exact low.csInf_eq.symm

theorem budgetScore_bound {B : Type} [Finite B] {p : F → E}
    (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) (i : Option Bool) (e : E) :
    |budgetScore x h q i e| ≤ 3 * (-log (μ.p e)) := by
  have b := commonScore_nonneg h q e
  have c := (privateScore_bounds h q id e).1
  have k := score_chain h q e
  have u := abs_le.mp (residualScore_bound x h q i e)
  rw [budgetScore,abs_le]
  cases i <;> constructor <;> linarith only [u.1,u.2,k,b,c]

theorem bounded_weighted_tangent (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) :
    ∃ l : E → ℝ, (∀ i, |l i| ≤ 3 * (-log (μ.p i))) ∧
      μ.p.expect l = weightedPrice μ x K t w ∧
      ∀ P : ProbDist E ℝ, weightedRate x K t w P ≤ P.expect l + divergence P.prob μ.p.prob := by
  obtain ⟨v,b,eq⟩ := (least_weighted μ x K a w).1
  obtain ⟨G,B,i,j,ν,p,q,h,u,c⟩ := budgets_design.mp b
  let g := budgetScore x h q
  let l := fun e => w.expect (fun i => g i e)
  have swap (P : ProbDist E ℝ) : P.expect l = w.expect (fun i => P.expect (g i)) :=
    (expect_swap w P g).symm
  refine ⟨l,?_,?_,fun P => ?_⟩
  · intro e
    have o (j) := abs_le.mp (budgetScore_bound x h q j e)
    exact abs_le.mpr ⟨(w.expect_const _).symm.trans_le (w.expect_mono fun k => (o k).1),
      (w.expect_mono fun k => (o k).2).trans_eq (w.expect_const _)⟩
  · rw [swap]
    simp only [g,budgetScore_mean]
    exact le_antisymm ((w.expect_mono u).trans_eq eq)
      (Experiment.weighted_le a (budgets_design.mpr ⟨_,_,i,j,ν,p,q,h,le_rfl,c⟩) w)
  obtain ⟨A,_,ρ,z,e⟩ := realize P
  rw [weighted_mass x K t w ρ z e,swap]
  refine (Experiment.weighted_le a (transport_budgets x h q c ρ z) w).trans_eq ?_
  simp only [expect_mass ρ z e,e,expect_add,expect_const,g]

theorem weighted_tangent (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) :
    ∃ l : E → ℝ, μ.p.expect l = weightedPrice μ x K t w ∧
      ∀ P : ProbDist E ℝ, weightedRate x K t w P ≤ P.expect l + divergence P.prob μ.p.prob := by
  obtain ⟨l,_,h⟩ := bounded_weighted_tangent μ x K a w
  exact ⟨l,h⟩

theorem empirical_weighted (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) (n : ℕ) [NeZero n] :
    (μ.iid n).p.expect (fun u => n * weightedRate x K t w (Law.empirical u)) ≤
      n * weightedPrice μ x K t w + (Fintype.card E - 1 : ℝ) := by
  obtain ⟨l,e,h⟩ := weighted_tangent μ x K a w
  have u := (μ.iid n).p.expect_mono (fun v => (h (Law.empirical v)).trans
    (add_le_add le_rfl (divergence_bound μ (Law.empirical v).nonneg)))
  rw [expect_const_mul]
  refine (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg n)).trans_eq ?_
  rw [expect_add,empirical_unbiased,e,mul_add,empirical_chi]

end Rati.Condensation.TwoReader.Histogram
