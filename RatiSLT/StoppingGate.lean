/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveTesting
import RatiSLT.FeedbackSeparation

/-! # Partial identification by a single stopping decision

The first probe is specified separately. After a positive first
action all subsequent probes are zero. After a negative first action
the original rule continues, with access to the whole history.
The chance of stopping can depend on the signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

variable {d t : ℝ} {s : Stream}

def gated (H : ProbePlan) (d : ℝ) : ProbePlan where
  pick
    | 0, _ => d
    | i + 1, a => if a 0 then 0 else H.pick (i + 1) a

theorem Bounded.gated (hb : H.Bounded) (hd : |d| ≤ 1) : (H.gated d).Bounded := by
  rintro (_ | i) a
  · exact hd
  change |if a 0 then 0 else H.pick (i + 1) a| ≤ 1
  split
  · norm_num
  exact hb _ _

theorem gated_probability (H : ProbePlan) (d u : ℝ) :
    ((H.gated d).actionLaw u).real {s | s 0 = true} = choice (d * u) true :=
  ((H.gated d).follows_actionLaw u).first_action true

theorem gated_growth (H : ProbePlan) (d : ℝ) (s : Stream) :
    (H.gated d).Growing coord s ↔ s 0 ≠ true ∧ H.Growing coord s := by
  rw [growing_iff, growing_iff, ← summable_nat_add_iff 2, ← summable_nat_add_iff
    (f := fun i => H.realized coord s i ^ 2) 2]
  have he (i : ℕ) : (H.gated d).realized coord s (i + 2) =
      if s 0 then 0 else H.realized coord s (i + 2) := rfl
  cases hs : s 0 <;> simp [he, hs]

theorem gated_shared_prefix (H : ProbePlan) (d u v : ℝ) (hs : s 0 = true) (n : ℕ) :
    (H.gated d).likelihoodRatio u (H.gated d) v coord s (n + 1) =
      choice (d * v) true / choice (d * u) true := by
  induction n with
  | zero =>
    rw [likelihoodRatio, history_succ, law_follow, law_follow]
    simp [coord, hs, gated, law_apply, likelihood]
  | succ i ih =>
    have hp : (H.gated d).pick (i + 1) (history coord (i + 1) s) = 0 := by
      change (if s 0 then 0 else _) = 0
      rw [ite_eq_left hs]
    rw [likelihoodRatio, history_succ, law_follow, law_follow, hp, zero_mul, zero_mul,
      mul_div_mul_right _ _ (choice_pos _ _).ne']
    exact ih

theorem gated_ae_grows (ht : H.FairGrowth) (d u : ℝ) :
    ∀ᵐ s ∂(H.gated d).actionLaw u, (H.gated d).Growing coord s ↔ s 0 ≠ true := by
  have hh := (stationary_growth H u).mpr ht
  filter_upwards [transfer_finite hh (H.gated d) u] with s hs
  rw [gated_growth]
  refine ⟨And.left, fun h => ⟨h, hs ?_⟩⟩
  rw [finite_iff, ← summable_nat_add_iff 2]
  have he (i : ℕ) : ((H.gated d).difference u H u).realized coord s (i + 2) = 0 := by
    change H.pick _ _ * u - (if s 0 then 0 else H.pick (i + 1) (history coord (i + 1) s)) * u = 0
    rw [ite_eq_right h, sub_self]
  simp [he]


theorem gated_ae_overlap (hb : H.Bounded) (ht : H.FairGrowth) (hd : |d| ≤ 1) (huv : u ≠ v) :
    ∀ᵐ s ∂(H.gated d).actionLaw u,
      s ∈ (H.gated d).overlapSet u (H.gated d) v ↔ s 0 = true := by
  filter_upwards [gated_ae_grows ht d u] with s hs
  simp only [overlapSet, mem_ofPred_eq, stationary_hellinger_iff (hb.gated hd) huv _ _, hs,
    ne_eq, not_not]

theorem gated_singularPart (hb : H.Bounded) (ht : H.FairGrowth) (hd : |d| ≤ 1) (huv : u ≠ v) :
    ((H.gated d).actionLaw u).singularPart ((H.gated d).actionLaw v) =
      ((H.gated d).actionLaw u).restrict {s | s 0 ≠ true} := by
  rw [singularPart_actionLaw]
  apply Measure.restrict_congr_set
  filter_upwards [gated_ae_overlap hb ht hd huv] with s hs
  exact not_congr hs

/-- Both a common part and a singular part of strictly positive mass. -/
theorem gated_partial (hb : H.Bounded) (ht : H.FairGrowth) (hd : |d| ≤ 1) (huv : u ≠ v) :
    ¬ (H.gated d).actionLaw u ≪ (H.gated d).actionLaw v ∧
    ¬ (H.gated d).actionLaw u ⟂ₘ (H.gated d).actionLaw v := by
  have ha := gated_ae_overlap hb ht hd huv
  rw [actionLaw_ac_iff, actionLaw_singular_iff]
  constructor
  · intro h
    have he : ∀ᵐ s ∂(H.gated d).actionLaw u, s 0 ≠ false := by
      filter_upwards [ha, h] with s hs h₁
      simp [(hs.mp h₁)]
    have h0 := ae_iff.mp he
    simp only [ne_eq, not_not] at h0
    have hf : ((H.gated d).actionLaw u).real {s | s 0 = false} = choice (d * u) false :=
      ((H.gated d).follows_actionLaw u).first_action false
    exact (choice_pos _ _).ne' (hf.symm.trans (by rw [measureReal_def, h0, ENNReal.toReal_zero]))
  intro h
  have he : ∀ᵐ s ∂(H.gated d).actionLaw u, s 0 ≠ true := by
    filter_upwards [ha, h] with s hs h₁
    exact mt hs.mpr h₁
  have h0 := ae_iff.mp he
  simp only [ne_eq, not_not] at h0
  exact (choice_pos _ _).ne' ((gated_probability H d u).symm.trans
    (by rw [measureReal_def, h0, ENNReal.toReal_zero]))

theorem gated_risk (hb : H.Bounded) (hg : H.FairGrowth) (hd : |d| ≤ 1)
    (huv : u ≠ v) (ht : 0 ≤ t) :
    (H.gated d).residualRisk u (H.gated d) v t =
      min (choice (d * u) true * t) (choice (d * v) true * (1 - t)) := by
  let A : Set Stream := {s | s 0 = true}
  have hm : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hp := choice_pos (d * u) true
  have hq := choice_pos (d * v) true
  have he (s : Stream) (h : s ∈ A) :
      Tendsto ((H.gated d).likelihoodRatio u (H.gated d) v coord s) atTop
        (𝓝 (choice (d * v) true / choice (d * u) true)) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact tendsto_const_nhds.congr (fun n => (gated_shared_prefix H d u v h n).symm)
  have hs : ∀ᵐ s ∂(H.gated d).actionLaw u,
      s ∉ A → ¬Summable ((H.gated d).hellinger u (H.gated d) v coord s) := by
    filter_upwards [gated_ae_overlap hb hg hd huv] with s ha
    exact mt ha.mp
  rw [residualRisk_of_ratio hm (div_pos hq hp).le he hs ht]
  unfold A
  rw [gated_probability, mul_min_of_nonneg _ _ hp.le, ← mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem fair_gate_error (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) :
    Tendsto (fun n => Channel.TwoState.risk
      ((H.gated 0).pairChannel u (H.gated 0) v n) 1 (1 / 2)) atTop (𝓝 (1 / 4)) := by
  have he := pair_risk_limit (H.gated 0) u (H.gated 0) v
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  rw [gated_risk hb hg (by simp) huv (by norm_num)] at he
  norm_num [choice_zero, ProbDist.uniform_apply] at he ⊢
  exact he

end Rati.SLT.DiscountProbe.ProbePlan
