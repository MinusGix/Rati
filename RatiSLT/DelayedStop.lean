/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OverlapReport
import RatiSLT.FeedbackSeparation

/-! # A fair stopping decision after an arbitrary prefix

Measure with the original rule for k actions. At step k, use a
zero probe and let the resulting fair action decide whether to
stop probing. On the continuation branch all the observations,
including this action, are available to the original rule.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Rati.Math Channel.TwoState
open ProbabilityTheory
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {t : ℝ}
variable {s : Stream}

def delayedStop (H : ProbePlan) (k : ℕ) : ProbePlan where
  pick i a :=
    if h : k < i then if a ⟨k, h⟩ then 0 else H.pick i a
    else if i = k then 0 else H.pick i a

theorem Bounded.delayedStop (hb : H.Bounded) (k : ℕ) : (H.delayedStop k).Bounded := by
  intro i a
  simp only [ProbePlan.delayedStop]
  split <;> split <;> first | exact hb i a | norm_num

theorem delayed_before (H : ProbePlan) (h : n < k) (a : Row n) :
    (H.delayedStop k).pick n a = H.pick n a := by
  simp [delayedStop, h.not_gt, h.ne]

theorem delayed_probe (H : ProbePlan) (k : ℕ) (a : Row k) :
    (H.delayedStop k).pick k a = 0 := by simp [delayedStop]

theorem delayed_after (H : ProbePlan) (h : k < n) (s : Stream) :
    (H.delayedStop k).pick n (history coord n s) =
      if s k then 0 else H.pick n (history coord n s) := by
  simp only [delayedStop, dite_eq_left h]
  rfl

theorem delayed_law (H : ProbePlan) (k : ℕ) (u : ℝ) (a : Row k) :
    (H.delayedStop k).law u k a = H.law u k a := by
  rw [law_apply, law_apply]
  have h : (H.delayedStop k).probes a = H.probes a :=
    funext fun i => H.delayed_before i.isLt _
  rw [h]

/-- The stopping coin is fair and independent of the prefix. -/
theorem delayed_integral (H : ProbePlan) (k : ℕ) (u : ℝ) (f : Row k → ℝ) :
    (∫ s in {s | s k = true}, f (history coord k s) ∂(H.delayedStop k).actionLaw u) =
      (H.law u k).expect f / 2 := by
  let G := H.delayedStop k
  let F := fun a : Row (k + 1) =>
    if a (Fin.last k) then f (initial (Nat.le_succ k) a) else 0
  have he : {s : Stream | s k = true}.indicator (fun s => f (history coord k s)) =
      fun s => F (history coord (k + 1) s) := by
    funext s
    simp only [F, indicator, mem_ofPred_eq]
    rfl
  have hm : MeasurableSet {s : Stream | s k = true} :=
    measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  have hx := G.follows_actionLaw u (k + 1)
  rw [← integral_indicator hm, he, ← integral_map hx.measurable.aemeasurable
    (measurable_of_finite F).aestronglyMeasurable, hx.map_eq, ProbDist.integral_toPMF,
    ProbDist.expect, sum_follow, ProbDist.expect, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hf (b : Bool) : F (follow a b) = if b then f a else 0 := by
    simp only [F, initial_follow]
    rw [show follow a b (Fin.last k) = b from Fin.snoc_last (α := fun _ => Bool) b a]
  simp [hf, G, law_follow, delayed_probe, delayed_law, choice_zero, ProbDist.uniform_apply]
  ring

theorem delayed_stop_mass (H : ProbePlan) (k : ℕ) (u : ℝ) :
    ((H.delayedStop k).actionLaw u).real {s | s k = true} = 1 / 2 := by
  simpa only [setIntegral_one_eq_measureReal, ProbDist.expect_const] using
    delayed_integral H k u (fun _ => 1)

theorem delayed_growth (H : ProbePlan) (k : ℕ) (s : Stream) :
    (H.delayedStop k).Growing coord s ↔ s k ≠ true ∧ H.Growing coord s := by
  rw [growing_iff, growing_iff, ← summable_nat_add_iff (k + 2), ← summable_nat_add_iff
    (f := fun i => H.realized coord s i ^ 2) (k + 2)]
  have he (i : ℕ) : (H.delayedStop k).realized coord s (i + (k + 2)) =
      if s k then 0 else H.realized coord s (i + (k + 2)) :=
    delayed_after H (show k < i + (k + 1) by omega) s
  cases hs : s k <;> simp [he, hs]

theorem delayed_ae_grows (hg : H.FairGrowth) (k : ℕ) (u : ℝ) :
    ∀ᵐ s ∂(H.delayedStop k).actionLaw u, (H.delayedStop k).Growing coord s ↔ s k ≠ true := by
  filter_upwards [transfer_finite ((stationary_growth H u).mpr hg) (H.delayedStop k) u]
    with s hs
  rw [delayed_growth]
  refine ⟨And.left, fun h => ⟨h, hs ?_⟩⟩
  rw [finite_iff, ← summable_nat_add_iff (k + 2)]
  have he (i : ℕ) : ((H.delayedStop k).difference u H u).realized coord s (i + (k + 2)) = 0 := by
    change H.pick (i + (k + 1)) (history coord _ s) * u -
      (H.delayedStop k).pick (i + (k + 1)) (history coord _ s) * u = 0
    rw [delayed_after H (by omega : k < i + (k + 1)) s, ite_eq_right h, sub_self]
  simp [he]


theorem delayed_overlap (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (k : ℕ) :
    (H.delayedStop k).overlapSet u (H.delayedStop k) v =ᵐ[(H.delayedStop k).actionLaw u]
      {s | s k = true} := by
  filter_upwards [delayed_ae_grows hg k u] with s hs
  simp only [overlapSet, mem_ofPred_eq, stationary_hellinger_iff (hb.delayedStop k) huv _ _,
    hs, ne_eq, not_not]

theorem delayed_commonMass (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (k : ℕ) :
    (H.delayedStop k).commonMass u (H.delayedStop k) v = 1 / 2 := by
  rw [commonMass, measureReal_def, measure_congr (delayed_overlap hb hg huv k)]
  exact delayed_stop_mass _ _ _

theorem delayed_ratio (H : ProbePlan) (u v : ℝ) (hs : s k = true) (hn : k ≤ n) :
    (H.delayedStop k).likelihoodRatio u (H.delayedStop k) v coord s n =
      H.likelihoodRatio u H v coord s k := by
  induction n, hn using Nat.le_induction with
  | base => rw [likelihoodRatio, likelihoodRatio, delayed_law, delayed_law]
  | succ n hn ih =>
    have hp : (H.delayedStop k).pick n (history coord n s) = 0 := by
      rcases hn.eq_or_lt with rfl | h
      · exact delayed_probe _ _ _
      rw [delayed_after H h, ite_eq_left hs]
    rw [likelihoodRatio, history_succ, law_follow, law_follow, hp, zero_mul, zero_mul,
      mul_div_mul_right _ _ (choice_pos _ _).ne']
    exact ih

/-- The only residual error is the ordinary risk of the prefix,
weighted by the chance of stopping. -/
theorem delayed_risk (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (k : ℕ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (H.delayedStop k).residualRisk u (H.delayedStop k) v t =
      Channel.TwoState.risk (H.pairChannel u H v k) 1 t / 2 := by
  let f (a : Row k) := min t (H.law v k a / H.law u k a * (1 - t))
  have hp : Channel.TwoState.risk (H.pairChannel u H v k) 1 t = (H.law u k).expect f := by
    rw [pair_risk_integral]
    change (∫ s, f (history coord k s) ∂H.actionLaw u) = _
    have hx := H.follows_actionLaw u k
    rw [← integral_map hx.measurable.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
      hx.map_eq, ProbDist.integral_toPMF]
  rw [residualRisk_restrict _ _ _ _ ht.1, hp, ← delayed_integral,
    Measure.restrict_congr_set (delayed_overlap hb hg huv k)]
  refine setIntegral_congr_fun (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
    fun s hs => ?_
  have he : Tendsto ((H.delayedStop k).likelihoodRatio u (H.delayedStop k) v coord s)
      atTop (𝓝 (H.likelihoodRatio u H v coord s k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (delayed_ratio H u v hs hn).symm
  rw [densityLimit_eq he, ENNReal.toReal_ofReal (likelihoodRatio_pos _ _ _ _ _ _ _).le]
  rfl

end Rati.SLT.DiscountProbe.ProbePlan
