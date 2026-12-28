/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GuardPrice

/-! # A sharp guarantee without a growth bound on the latent odds

The algorithm uses the original null odds. Clipping the unknown
latent odds is only a proof device to obtain a comparison valid
along every small-odds subsequence.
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

omit [IsProbabilityMeasure P] in
theorem decisionGap_congr {T : ℕ → ℝ} (he : S n = T n) (P : Measure Ω) (D : Design)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (R : ℕ → ℝ) (p : ℝ) (u : Ω → ℝ) :
    decisionGap P D Y R S p n u = decisionGap P D Y R T p n u := by
  simp only [decisionGap, weightedMean, signalReport, fullReport, he]

theorem guard_small (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hp : 0 < p) (hc : c < leastGap p) :
    ∀ᶠ n in atTop, S n ≤ 1 / Real.log (time (D n)) →
      c < decisionGap P D Y R S p n (guardedCut D Y R p n) / priceUnit D R p n := by
  let a := (c + leastGap p) / 2
  have ha : a < leastGap p := by unfold a; linarith
  have hl : c < a := by unfold a; linarith
  obtain ⟨h, hr⟩ := clipped_adjusted ht hv hs
  have hh := robust_guarantee hx hd ht h (clippedOdds_nonneg hs D) hv hr hp ha
  have ht' := ((guardRate_zero ht).const_sub 1).mul_const a
  rw [sub_zero, one_mul] at ht'
  filter_upwards [hh, hs, ht'.eventually (lt_mem_nhds hl), priceUnit_pos ht hv hp, hv.positive,
    hv.grows.eventually (eventually_gt_atTop 1)] with n hn hi hg hp' hr' ht₁ hu
  have he : clippedOdds D S n = S n := min_eq_left hu
  have hk := hn.1
  rw [decisionGap_congr he] at hk
  have hm : 0 ≤ 1 - guardRate D n := sub_nonneg.mpr (clipUnit_mem _).2
  refine (hg.trans_le (mul_le_mul_of_nonneg_left hk.le hm)).trans_le ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (guardedCut_bounds (hx n) hr'.le ht₁ hi hp).1 hp'.le

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Tendsto (atomSize D (adjustedAtom D R S)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    {K : ℝ} (hK : 0 < K)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
include hx hd ht hg hs hK hu

/-- Every row with large odds eventually beats any constant on the reference scale. -/
theorem guard_high (hp : 0 < p) (c : ℝ) :
    ∀ᶠ n in atTop, 1 / Real.log (time (D n)) ≤ S n →
      c < decisionGap P D Y R S p n (guardedCut D Y R p n) / priceUnit D R p n := by
  obtain ⟨hv, h⟩ := polynomial_atoms ht hg hs hu
  apply guard_escape hx hd ht h hs hp hK hu _ hv
  simpa only [Real.rpow_ofNat] using priceUnit_log ht hv hp hK hu 3

theorem guarded_guarantee (hp : 0 < p) (hc : c < leastGap p) :
    ∀ᶠ n in atTop,
      c < decisionGap P D Y R S p n (guardedCut D Y R p n) / priceUnit D R p n ∧
        decisionGap P D Y R S p n (guardedCut D Y R p n) ≤ rewardDistance P D Y R S p n := by
  obtain ⟨hv, h⟩ := polynomial_atoms ht hg hs hu
  have hh := reward_tradeoff hx hd ht h hs hp
  filter_upwards [guard_small hx hd ht hv hs hp hc,
    guard_high hx hd ht hg hs hK hu hp c, hh.first, hh.second] with n hl hr hf ha
  exact ⟨(le_total (S n) (1 / Real.log (time (D n)))).elim hl hr,
    hf.le_tv ha (guardedCut_valid (hx n) R p)⟩

end Rati.SLT.DiscountProbe.Local
