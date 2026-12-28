/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GuardGuarantee

/-! # Which latent priors attain the guarantee?

Convergence to the saddle value forces all late rows onto the small
side of the split. There the unsmoothed cutoff and the best possible
rule have exactly the same least favorable odds.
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

theorem low_of_ratio (ht : Tendsto (fun n => strength (D n)) atTop atTop) (hv : DominantAtom D R)
    {K : ℝ} (hK : 0 < K)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n))) (hp : 0 < p)
    (hk : Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 k)) :
    ∀ᶠ n in atTop, S n ≤ 1 / Real.log (time (D n)) := by
  have hh := hk.mul (priceUnit_log ht hv hp hK hu 1)
  simp only [Real.rpow_one, mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one), priceUnit_pos ht hv hp,
    (time_top (n := id) ht).eventually (eventually_gt_atTop 1)] with n hi hh' hn
  rw [mul_comm (Real.log _), ← mul_assoc, div_mul_cancel₀ _ hh'.ne'] at hi
  exact (le_div_iff₀ (Real.log_pos hn)).mpr hi.le

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Tendsto (atomSize D (adjustedAtom D R S)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    {K : ℝ} (hK : 0 < K)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
include hx hd ht hg hs hK hu

theorem guard_to_price (hp : 0 < p)
    (hlim : Tendsto (fun n => decisionGap P D Y R S p n (guardedCut D Y R p n) /
      priceUnit D R p n) atTop (𝓝 (leastGap p))) :
    Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 (leastPrice p)) := by
  have hg' := guard_high hx hd ht hg hs hK hu hp (leastGap p + 1)
  have hlow : ∀ᶠ n in atTop, S n ≤ 1 / Real.log (time (D n)) := by
    filter_upwards [hg', hlim.eventually (gt_mem_nhds (lt_add_one _))] with n hn hv
    exact le_of_not_gt fun he => hv.not_ge (hn he.le).le
  obtain ⟨hv, _⟩ := polynomial_atoms ht hg hs hu
  obtain ⟨h, hl⟩ := hv.adjusted hs (small_adjustment ht hv hs hlow)
  apply (robust_sharp_iff hx hd ht h hs hv hl hp).mp
  have ha := (guardRate_zero ht).const_sub 1
  rw [sub_zero] at ha
  have h₁ := hlim.div ha one_ne_zero
  rw [div_one] at h₁
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a hb => ?_⟩
  · exact (robust_guarantee hx hd ht h hs hv hl hp ha).mono fun _ hi => hi.1
  filter_upwards [h₁.eventually (gt_mem_nhds hb), ha.eventually (lt_mem_nhds zero_lt_one),
    hv.grows.eventually (eventually_gt_atTop 1), hs, hv.positive, priceUnit_pos ht hv hp]
    with n hn hpos hh hi hr hprice
  refine lt_of_le_of_lt ?_ hn
  rw [Pi.div_apply, le_div_iff₀ hpos, mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (guardedCut_bounds (hx n) hr.le hh hi hp).1 hprice.le

theorem price_to_tv (hp : 0 < p)
    (hk : Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 (leastPrice p))) :
    Tendsto (fun n => rewardDistance P D Y R S p n / priceUnit D R p n)
      atTop (𝓝 (leastGap p)) := by
  obtain ⟨hv, _⟩ := polynomial_atoms ht hg hs hu
  have hb := low_of_ratio ht hv hK hu hp hk
  obtain ⟨h, hl⟩ := hv.adjusted hs (small_adjustment ht hv hs hb)
  exact (tv_sharp_iff hx hd ht h hs hv hl hp).mpr hk

theorem tv_to_guard (hp : 0 < p)
    (hl : Tendsto (fun n => rewardDistance P D Y R S p n / priceUnit D R p n)
      atTop (𝓝 (leastGap p))) :
    Tendsto (fun n => decisionGap P D Y R S p n (guardedCut D Y R p n) /
      priceUnit D R p n) atTop (𝓝 (leastGap p)) := by
  obtain ⟨hv, _⟩ := polynomial_atoms ht hg hs hu
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · exact (guarded_guarantee hx hd ht hg hs hK hu hp ha).mono fun _ hi => hi.1
  filter_upwards [hl.eventually (gt_mem_nhds ha), priceUnit_pos ht hv hp,
    guarded_guarantee hx hd ht hg hs hK hu hp (leastGap_pos hp)] with n hi hn hh
  exact (div_le_div_of_nonneg_right hh.2 hn.le).trans_lt hi

theorem guarded_sharp_iff (hp : 0 < p) :
    Tendsto (fun n => decisionGap P D Y R S p n (guardedCut D Y R p n) /
      priceUnit D R p n) atTop (𝓝 (leastGap p)) ↔
    Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 (leastPrice p)) :=
  ⟨guard_to_price hx hd ht hg hs hK hu hp, fun hk =>
    tv_to_guard hx hd ht hg hs hK hu hp (price_to_tv hx hd ht hg hs hK hu hp hk)⟩

theorem distance_sharp_iff (hp : 0 < p) :
    Tendsto (fun n => rewardDistance P D Y R S p n / priceUnit D R p n)
      atTop (𝓝 (leastGap p)) ↔
    Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 (leastPrice p)) :=
  ⟨fun hl => guard_to_price hx hd ht hg hs hK hu hp
    (tv_to_guard hx hd ht hg hs hK hu hp hl), price_to_tv hx hd ht hg hs hK hu hp⟩

theorem guarded_optimal_iff (hp : 0 < p)
    (hk : Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 (leastPrice p)))
    (hU : ∀ᶠ n in atTop, Retention (U n)) :
    Tendsto (fun n => decisionGap P D Y R S p n (U n) / priceUnit D R p n)
      atTop (𝓝 (leastGap p)) ↔
    Tendsto (fun n => weightedMean P (fun ω => |U n ω -
        referenceCut D Y R (robustShare p) n ω|) (signalReport D Y R S 0 n))
      atTop (𝓝 0) := by
  obtain ⟨hv, _⟩ := polynomial_atoms ht hg hs hu
  have hb := low_of_ratio ht hv hK hu hp hk
  obtain ⟨h, hl⟩ := hv.adjusted hs (small_adjustment ht hv hs hb)
  exact least_optimal_iff hx hd ht h hs hv hl hp hk hU

end Rati.SLT.DiscountProbe.Local
