/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FollowupPosterior

/-! # The limit of an adaptive follow-up experiment

For arbitrary finite state and answer spaces, observing the growing
continuation is equivalent in the limit to retaining the initial
record and the true answer. This is a two-way simulation statement,
so it applies also to decisions that vary with sample size.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}
open Channel
variable {J : ProbePlan} {A : Type*} [Fintype A] [DecidableEq A]
    {k : ℕ} {d : Row k → Θ → ℝ} {f : Row k → Θ → A}

omit [Fintype Θ] in
theorem followup_initial (F : Θ → ProbePlan) (J : ProbePlan) (d : Row k → Θ → ℝ) (i : Θ) :
    (followupFamily F J d i).law 1 k = (F i).law 1 k := by
  ext a
  exact followup_law _ _ _ a

theorem followup_mean (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (hb : J.Bounded)
    (hg : J.FairGrowth) (hd : Encodes d f) (g : (Θ → ℝ) → ℝ) :
    limitingMean π (followupFamily F J d) (fun _ => 1) g =
      Channel.posteriorMean π (answered F f) g := by
  rw [answered, question_posteriorMean, limitingMean]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · next hi =>
    congr 1
    let K := answered F f
    change _ = ((F i).law 1 k).expect (fun a => g (K.reversal π (a, f a i)).prob)
    rw [← followup_initial F J d i, law_expect_integral]
    refine integral_congr_ae ?_
    filter_upwards [followup_posterior F hb hg hd hi] with s hs
    rw [hs]
  next hi =>
    rw [(not_lt.mp hi).antisymm (π.nonneg i), zero_mul]

theorem followup_posterior_limit (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (hb : J.Bounded)
    (hg : J.FairGrowth) (hd : Encodes d f) :
    PosteriorLimit π (followupRecords F J d) (answered F f) := by
  intro g B hc he
  rw [← followup_mean π F hb hg hd]
  exact predictive_mean_limit _ _ _ hc he

variable [Nonempty Θ] [Nonempty A]

theorem followup_limit (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth)
    (hd : Encodes d f) :
    LimitExperiment (followupRecords F J d) (answered F f) :=
  (followup_posterior_limit ProbDist.uniform F hb hg hd).limit (record_refining _ _)
    (fun i => by rw [ProbDist.uniform_apply]; positivity)

omit [Fintype Θ] in
theorem followup_dominates [Finite Θ] (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth)
    (hd : Encodes d f) (n : ℕ) :
    (answered F f).BlackwellDominates (followupRecords F J d n) := by
  let _ := Fintype.ofFinite Θ
  exact (followup_limit F hb hg hd).dominates (record_refining _ _) n

omit [Nonempty A] in
theorem followup_information (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (hb : J.Bounded)
    (hg : J.FairGrowth) (hd : Encodes d f) :
    let K := recordChannel F (fun _ => 1) k
    Tendsto (fun n => mutualInfo π (followupRecords F J d n)) atTop
      (𝓝 (mutualInfo π K +
        (K.marginal π).expect (fun a => entropy ((K.reversal π a).map (f a))))) := by
  have he := (followup_posterior_limit π F hb hg hd).info
  rwa [answered, question_info] at he

omit [Nonempty Θ] [Nonempty A] in
theorem followup_value {B : Type*} [Fintype B] [Nonempty B] (π : ProbDist Θ ℝ)
    (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth) (hd : Encodes d f)
    (w : Θ → B → ℝ) :
    let K := recordChannel F (fun _ => 1) k
    Tendsto (fun n => (followupRecords F J d n).bayesValue π w) atTop
      (𝓝 ((K.marginal π).expect fun a => (Channel.ofDet (f a)).bayesValue
        (K.reversal π a) w)) := by
  have he := (followup_posterior_limit π F hb hg hd).bayes w
  rwa [answered, question_value] at he

end Rati.SLT.DiscountProbe.ProbePlan
