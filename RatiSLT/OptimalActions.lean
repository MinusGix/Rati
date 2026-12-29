/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordValues

/-! # When does a decision reach the full information value?

All surviving states must have a common optimal action on almost
every record. This criterion includes ties and priors with zeros.
When it holds, every posterior optimizer eventually succeeds on
each such record, independently of how ties are broken.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}
open Channel
variable {g : (Θ → ℝ) → ℝ} {B : ℝ}
variable {A : Type*} [Fintype A] [Nonempty A] {w : Θ → A → ℝ}

def recordLoss (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ) (w : Θ → A → ℝ) :=
  limitingMean π F x (fun p => decisionLoss p w)

theorem loss_test_bound (w : Θ → A → ℝ) (p : ProbDist Θ ℝ) :
    ‖decisionLoss p.prob w‖ ≤ spread w := by
  rw [Real.norm_of_nonneg (decisionLoss_nonneg p.nonneg w)]
  exact decisionLoss_le_spread _ _

theorem recordLoss_limit (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (w : Θ → A → ℝ) :
    Tendsto (fun n => informedValue π.prob w - (recordChannel F x n).bayesValue π w)
      atTop (𝓝 (recordLoss π F x w)) := by
  simp only [bayes_loss, ← marginal_expect_rows]
  exact predictive_mean_limit π F x (decisionLoss_continuous w) (loss_test_bound w)

theorem recordValue_limit (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (w : Θ → A → ℝ) :
    Tendsto (fun n => (recordChannel F x n).bayesValue π w)
      atTop (𝓝 (informedValue π.prob w - recordLoss π F x w)) := by
  simpa only [sub_sub_cancel] using (recordLoss_limit π F x w).const_sub (informedValue π.prob w)

theorem recordLoss_nonneg (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (w : Θ → A → ℝ) : 0 ≤ recordLoss π F x w :=
  ge_of_tendsto (recordLoss_limit π F x w) (Eventually.of_forall fun _ =>
    sub_nonneg.mpr (bayesValue_le_informed _ _ _))

/-- A common optimum among the hypotheses that survive this record. -/
def sharedOptimum (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (w : Θ → A → ℝ) (i : Θ) (s : Stream) :=
  ∃ a, ∀ j, 0 < π j → s ∈ (F i).overlapSet (x i) (F j) (x j) → stateOptimal w j a

def compatible (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ) (w : Θ → A → ℝ) :=
  ∀ i, 0 < π i → ∀ᵐ s ∂(F i).actionLaw (x i), sharedOptimum π F x w i s

theorem ae_sharedOptimum (F : Θ → ProbePlan) (x : Θ → ℝ) (hi : 0 < π i)
    (w : Θ → A → ℝ) :
    ∀ᵐ s ∂(F i).actionLaw (x i),
      decisionLoss (limitPosterior π F x i hi s).prob w = 0 ↔
        sharedOptimum π F x w i s := by
  filter_upwards [ae_recordPosterior F x hi] with s hs
  rw [decisionLoss_zero_iff (limitPosterior π F x i hi s).nonneg]
  simp only [hs.2, and_imp, sharedOptimum]

theorem recordLoss_zero_iff :
    recordLoss π F x w = 0 ↔ compatible π F x w := by
  rw [recordLoss, limitingMean_zero_iff π F x (decisionLoss_continuous w)
    (fun p => decisionLoss_nonneg p.nonneg w) (loss_test_bound w)]
  exact forall_congr' fun i => forall_congr' fun hi => eventually_congr
    (ae_sharedOptimum F x hi w)

theorem decision_success_iff :
    Tendsto (fun n => (recordChannel F x n).bayesValue π w)
      atTop (𝓝 (informedValue π.prob w)) ↔ compatible π F x w := by
  rw [← recordLoss_zero_iff]
  constructor
  · intro h
    have he := tendsto_nhds_unique (recordValue_limit π F x w) h
    exact sub_eq_self.mp he
  intro he
  simpa only [he, sub_zero] using recordValue_limit π F x w

omit [Fintype A] [Nonempty A] in
theorem compatible_iff_full (hp : ∀ i, 0 < π i) :
    compatible π F x w ↔
      ∀ i, ∀ᵐ s ∂(F i).actionLaw (x i),
        ∃ a, ∀ j, s ∈ (F i).overlapSet (x i) (F j) (x j) → stateOptimal w j a := by
  simp only [compatible, sharedOptimum, hp, true_implies]

omit [Fintype A] [Nonempty A] in
theorem compatible.prior (h : compatible π F x w) {ρ : ProbDist Θ ℝ}
    (ha : AbsCont ρ π) : compatible ρ F x w := by
  intro i hi
  filter_upwards [h i (ha.pos_of_pos hi)] with s hs
  obtain ⟨a, ha'⟩ := hs
  exact ⟨a, fun j hj => ha' j (ha.pos_of_pos hj)⟩

omit [Fintype A] in
theorem compatible.ae_eventual [Finite A] (h : compatible π F x w) (hi : 0 < π i) :
    ∀ᵐ s ∂(F i).actionLaw (x i), ∀ᶠ n in atTop, ∀ a,
      posteriorOptimal (recordPosterior π F x s n).prob w a →
        ∀ j, 0 < π j → s ∈ (F i).overlapSet (x i) (F j) (x j) → stateOptimal w j a := by
  let _ := Fintype.ofFinite A
  filter_upwards [ae_recordPosterior F x hi, ae_sharedOptimum F x hi w, h i hi]
    with s hs he hc
  filter_upwards [posteriorOptimal_eventually hs.1 w] with n hn a ha j hj ho
  exact optimal_of_loss_zero (limitPosterior π F x i hi s).nonneg (hn a ha)
    (he.mpr hc) ((hs.2 j).mpr ⟨hj, ho⟩)

end Rati.SLT.DiscountProbe.ProbePlan
