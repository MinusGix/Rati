/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WorstPrior
import RatiSLT.PooledActions

/-! # Limiting Bayes risk for retained observations -/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set

variable {Θ : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}

def beforeLast (w : History A (n + 1)) : History A n :=
  fun i => w i.castSucc

theorem accumulated_forget (P : Sequence Θ A) (n : ℕ) (x : Θ) (g : History A n → ℝ) :
    (accumulated P (n + 1) x).expect (fun w => g (beforeLast w)) =
      (accumulated P n x).expect g := by
  let e := Fin.snocEquiv (n := n) (fun i => A i.val)
  rw [ProbDist.expect, ← e.sum_comp, Fintype.sum_prod_type_right, ProbDist.expect]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he (a : A n) : beforeLast (e (a,w)) = w := by
    funext i
    simp only [beforeLast, e, Fin.snocEquiv_apply, Fin.snoc_castSucc]
  have hp (a : A n) : accumulated P (n + 1) x (e (a,w)) =
      accumulated P n x w * P n x a := by
    rw [accumulated, ProbDist.pi_apply, Fin.prod_univ_castSucc]
    simp only [e, Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
      Fin.val_last]
    rfl
  simp only [he, hp]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]

end Rati.Learning.Experiments

namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped Topology

variable {W B : Type*} [MeasurableSpace W] [Fintype B] [Nonempty B]
    {L : W → B → ℝ} {A : ℕ → Type*} [∀ i, Fintype (A i)]

theorem accumulated_antitone {Q : ∀ n, LawFamily W (History A n)}
    {P : Sequence W A} (he : ∀ n, (Q n).law = accumulated P n)
    (hl : BoundedLoss L) (π : Measure W) [IsProbabilityMeasure π] :
    Antitone (fun n => (Q n).optimalRisk π L) := by
  apply antitone_nat_of_succ_le
  intro n
  let d := (Q n).posteriorAction π L
  refine ((Q (n + 1)).optimalRisk_le hl (fun w => d (beforeLast w))).trans_eq ?_
  unfold optimalRisk policyRisk
  simp only [he]
  exact integral_congr_ae (.of_forall fun w => accumulated_forget P n w fun v => L w (d v))

end Rati.SLT.LawFamily

namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}
variable {g : Population → ℝ} {π : Measure Population} [IsProbabilityMeasure π]
variable {B : Type*} [Fintype B] [Nonempty B] {L : Population → B → ℝ}

theorem pooled_risk_antitone (S : Schedule) (hl : BoundedLoss L) (π : Measure Population)
    [IsProbabilityMeasure π] :
    Antitone (fun n => (S.pooledFamily n).optimalRisk π L) :=
  accumulated_antitone (P := S.experiments) (fun _ => rfl) hl π

theorem pooled_worst_limit (S : Schedule) (hl : BoundedLoss L) :
    Tendsto (fun n => (S.pooledFamily n).worstRisk L) atTop
      (𝓝 (limitingRisk S.pooledFamily L)) := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  exact worstRisk_limit hl (fun _ => pooled_risk_antitone _ hl _)

theorem pooled_worst_prior (S : Schedule)
    (hc : ∀ a, Continuous (fun μ => L μ a)) (hn : ∀ μ a, 0 ≤ L μ a) :
    ∃ ρ : ProbabilityMeasure Population,
      (∀ n, limitingRisk S.pooledFamily L ≤
        (S.pooledFamily n).optimalRisk (ρ : Measure Population) L) ∧
      Tendsto (fun n => (S.pooledFamily n).optimalRisk (ρ : Measure Population) L)
        atTop (𝓝 (limitingRisk S.pooledFamily L)) := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  exact fixed_worst_prior S.continuous_pooled hc hn
    (fun _ => pooled_risk_antitone _ (.of_continuous hc hn) _)

theorem pooled_worst_zero_iff (hs : Vanishing S)
    (hc : ∀ a, Continuous (fun μ => L μ a)) (hn : ∀ μ a, 0 ≤ L μ a) :
    limitingRisk S.pooledFamily L = 0 ↔ CommonActionOn S.features L univ := by
  have hl := BoundedLoss.of_continuous hc hn
  rw [← pooled_all_action_iff hs hl]
  constructor
  · intro h π hπ
    have ht := pooled_worst_limit S hl
    rw [h] at ht
    exact squeeze_zero (fun n => (S.pooledFamily n).optimalRisk_nonneg hl π)
      (fun n => (S.pooledFamily n).le_worstRisk hl π) ht
  intro h
  obtain ⟨ρ, _, ht⟩ := pooled_worst_prior S hc hn
  exact tendsto_nhds_unique ht (h (ρ : Measure Population) inferInstance)

end Rati.SLT.DiscountProbe.FreshPanel
