/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TailShare
import RatiSLT.ScoreMargin

/-! # Score tail bounds for the gain of a hard cutoff

The probability of a non-null branch increases with absolute score.
Consequently the reference tail has at least its ordinary probability
under this first report. The second report is bounded by one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {b k : ℝ} {U : ℕ → Ω → ℝ}
variable {n : ℕ}

theorem nonnull_mono {ι : Type*} [Fintype ι] {d : ι → ℝ} {a a' : ι → Bool}
    {r ρ : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ ρ) (he : |score d 0 a| ≤ |score d 0 a'|) :
    signalMoment r ρ 0 (likelihood d a) ≤ signalMoment r ρ 0 (likelihood d a') := by
  have h₀ (u : ι → Bool) :
      direct (likelihood d u) (signalDensity ρ 0) = mixture ρ (likelihood d u) 1 := by
    rw [← signal_density (continuous_likelihood d u) ρ le_rfl]
    have ht : signalTilt 0 (likelihood d u) = likelihood d u := by ext; simp [signalTilt]
    simp [signalNumerator, ht, mixture, Pi.one_def]
  have hm := (density_even ρ le_rfl).evidence_mono (fun x hx =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (priorDensity_pos hs hx).le) he
  rw [h₀, h₀, div_le_div_iff₀ (likelihood_pos _ _ _) (likelihood_pos _ _ _)] at hm
  rw [signalMoment_zero, signalMoment_zero, nonnull, nonnull, div_le_div_iff₀
    (mixed_evidence_pos hr hs _ _) (mixed_evidence_pos hr hs _ _)]
  linarith only [mul_le_mul_of_nonneg_left hm hr]

omit [MeasurableSpace Ω] in
theorem nonnull_score_mono (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hv : 1 < atomSize D V n)
    {ω ω' : Ω}
    (he : scorePosition D Y (atomSize D V) n ω ≤ scorePosition D Y (atomSize D V) n ω') :
    signalReport D Y R S 0 n ω ≤ signalReport D Y R S 0 n ω' := by
  unfold scorePosition statistic tilt at he
  rw [div_le_div_iff_of_pos_right (mul_pos zero_lt_two (Real.log_pos hv)), sq_le_sq,
    abs_div, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr (root_pos _).ne')] at he
  exact nonnull_mono hr hs he

theorem gain_tail_lower (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hv : 1 < atomSize D (adjustedAtom D R S) n)
    (hp : 0 < p) (hbc : b ^ 2 ≤ c ^ 2) :
    decisionGap P D Y R S p n (gainCut D Y R S n b) *
      P.real {ω | c ^ 2 < scorePosition D Y (atomSize D R) n ω} ≤
    decisionGap P D Y R S p n (referenceCut D Y R c n) := by
  have hv' := hv.trans_le (adjusted_size hs hv)
  have ho := reward_order hx hr hs hv' hp
  have hq := scoreFraction_mem hs hv
  let a := scoreFraction D R S n * b ^ 2
  have ha : a ≤ c ^ 2 := (mul_le_of_le_one_left (sq_nonneg _) hq.2).trans hbc
  have he : gainCut D Y R S n b = belowScore (scorePosition D Y (atomSize D R) n) a := by
    unfold gainCut belowScore a
    congr 1
    ext
    rw [mem_ofPred_eq, mem_ofPred_eq, scoreFraction_eq hs hv Y,
      mul_le_mul_iff_right₀ hq.1]
  rw [he]
  exact le_trans (mul_le_mul_of_nonneg_left
    (ho.first.le_tail ho.measurable (fun _ _ => nonnull_score_mono hr hs hv') _)
    (sub_nonneg.mpr (ho.cutoff a))) (ho.later_gain ha)

theorem gain_tail_upper (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hv : 1 < atomSize D R n)
    (hp : 0 < p) (b : ℝ) :
    decisionGap P D Y R S p n (referenceCut D Y R b n) ≤
      P.real {ω | b ^ 2 < scorePosition D Y (atomSize D R) n ω} /
        (∫ ω, fullReport D Y R S p n ω ∂P) := by
  have ho := reward_order hx hr hs hv hp
  exact (sub_le_sub (ho.first.mem (Retention.below ho.measurable (b ^ 2))).2 le_rfl).trans
    (ho.second.tail_le ho.measurable
      (fun _ => (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _) hs hp hr).2) _)

end Rati.SLT.DiscountProbe.Local
