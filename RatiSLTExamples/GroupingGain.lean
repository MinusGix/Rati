/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AllocationLog
import RatiSLT.SeparateSigns

/-! # The full logarithmic gain at a common price

If the exposure of each new person tends to a positive
constant, splitting their record places the decision on
the opposite side of the transition for an interval of
price multipliers.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}

def groupingGain (S : Schedule) (p : unitInterval) (C : ℕ → ℝ) (n : ℕ) :=
  switchRisk S.separate p n (C n) / switchRisk S p n (C n)

theorem separated_rate (hs : Pooled S 1) (hd : Tendsto S.d atTop (𝓝 0))
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 2 < b) :
    bestRisk S.separate (equalMeanPrior p uniformWeight 0) (exposurePrice S b) =Θ[atTop]
      fun n => √(log (S.exposure n)) / √(S.exposure n) := by
  have hi := boundedInfo_of_limit (Schedule.separate_weak hd)
  have hs' := (S.separate_pooled).mpr hs
  have hh := exposure_above hi hs' hp hp' (zero_lt_two.trans hb)
    (by norm_num : (0 : ℝ) < 4) (hs'.weak_fisher (Schedule.separate_weak hd)) (by nlinarith)
  unfold exposurePrice at hh
  rwa [S.separate_exposure] at hh

theorem grouped_rate (hs : Pooled S 1) (hd : Tendsto S.d atTop (𝓝 0))
    (hr : 0 < r) (he : Tendsto (fun i => info (S.m i) (S.d i)) atTop (𝓝 r))
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b) (hu : b ^ 2 < strongEfficiency r) :
    bestRisk S (equalMeanPrior p uniformWeight 0) (exposurePrice S b) =Θ[atTop]
      fun n => 1 / (√(S.exposure n) * √(log (S.exposure n))) :=
  (exposure_below (boundedInfo_of_limit he) hs hp hp' hb (strongEfficiency_pos hr)
    (hs.strong_fisher hr hd he) hu).trans_eventuallyEq
      (.of_forall fun n => windowRate_eq (S.exposure n))

theorem grouping_gain (hs : Pooled S 1) (hd : Tendsto S.d atTop (𝓝 0))
    (hr : 0 < r) (he : Tendsto (fun i => info (S.m i) (S.d i)) atTop (𝓝 r))
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 2 < b) (hu : b ^ 2 < strongEfficiency r) :
    groupingGain S p (exposurePrice S b) =Θ[atTop] fun n => log (S.exposure n) := by
  have h₁ := separated_rate hs hd hp hp' hb
  have h₂ := grouped_rate hs hd hr he hp hp' (zero_lt_two.trans hb) hu
  refine (h₁.div h₂).trans_eventuallyEq ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n h
  have := log_pos h
  have := zero_lt_one.trans h
  field_simp
  rw [sq_sqrt (log_pos h).le]

theorem exists_grouping_gain (hs : Pooled S 1) (hd : Tendsto S.d atTop (𝓝 0))
    (hr : 0 < r) (he : Tendsto (fun i => info (S.m i) (S.d i)) atTop (𝓝 r)) :
    ∃ b > (2 : ℝ), ∀ p : unitInterval, 0 < p.val → p.val < 1 →
      groupingGain S p (exposurePrice S b) =Θ[atTop] fun n => log (S.exposure n) := by
  have h : 2 < √(strongEfficiency r) := by
    rw [lt_sqrt zero_le_two]
    norm_num
    exact strongEfficiency_gt hr
  obtain ⟨b, hb, hb'⟩ := exists_between h
  exact ⟨b, hb, fun _ hp hp' => grouping_gain hs hd hr he hp hp' hb
    ((lt_sqrt (zero_lt_two.trans hb).le).mp hb')⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
