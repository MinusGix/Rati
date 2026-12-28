/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.HardCut

/-! # Thresholds which fit below the moderate deviation boundary

The condition is a bound on the upper limit of the log size
divided by log time. It permits oscillating null odds and equality
at the boundary. In the strict interior the cap is eventually idle.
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
variable {K : ℝ} {A : ℕ → ℝ}

/-- For every fixed share below the saddle share the tail exponent
eventually costs at most p/4 on the log time scale. -/
def FitsCutoff (D : Design) (R : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ c ∈ Ioo 0 (robustShare p), ∀ᶠ n in atTop,
    c ^ 2 * Real.log (atomSize D R n) ≤ p / 4 * Real.log (time (D n))

def safeBudget (D : Design) (R : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  min (robustShare p) (inward (Real.sqrt (p / 2)) (time (D n)) /
    Real.sqrt (2 * Real.log (atomSize D R n)))

def safeCut (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  referenceCut D Y R (safeBudget D R p n) n

theorem FitsCutoff.bound (hw : FitsCutoff D R p) (hp : 0 < p) :
    ∃ K > 0, ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)) := by
  have hb := (robustShare_mem hp).1
  refine ⟨p / 4 / (robustShare p / 2) ^ 2, by positivity, ?_⟩
  filter_upwards [hw _ ⟨half_pos hb, half_lt_self hb⟩] with n hn
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hn

theorem fits_of_bound (hp : 0 < p)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
    (hk : K * robustShare p ^ 2 ≤ p / 4) : FitsCutoff D R p := by
  intro d hd
  filter_upwards [hu] with n hn
  have ht : 1 ≤ time (D n) := by unfold time; linarith only [strength_nonneg (D n)]
  have hh : d ^ 2 * K ≤ p / 4 := by
    rcases le_total K 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans (by positivity)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.1.le hd.2.le 2) h).trans hk
  refine (mul_le_mul_of_nonneg_left hn (sq_nonneg d)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (Real.log_nonneg ht)

theorem inward_room (hv : Tendsto (atomSize D R) atTop atTop) (hp : 0 < p)
    (hc : c < b)
    (he : ∀ᶠ n in atTop, b ^ 2 * Real.log (atomSize D R n) ≤ p / 4 * Real.log (time (D n))) :
    ∀ᶠ n in atTop, c < inward (Real.sqrt (p / 2)) (time (D n)) /
      Real.sqrt (2 * Real.log (atomSize D R n)) := by
  have ht := (Real.tendsto_log_atTop.comp hv).const_mul_atTop zero_lt_two
  have ht' := (Real.tendsto_sqrt_atTop.comp ht).const_mul_atTop (sub_pos.mpr hc)
  filter_upwards [he, ht'.eventually (eventually_gt_atTop 6),
    hv.eventually (eventually_gt_atTop 1)] with n hn ha hv'
  have h₁ := Real.log_pos hv'
  have ht₁ : 1 ≤ time (D n) := by unfold time; linarith only [strength_nonneg (D n)]
  have hh : b * Real.sqrt (2 * Real.log (atomSize D R n)) ≤
      Real.sqrt (p / 2) * Real.sqrt (Real.log (time (D n))) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (Real.log_nonneg ht₁)]
    linarith only [hn]
  rw [lt_div_iff₀ (by positivity), inward]
  change 6 < (b - c) * Real.sqrt (2 * Real.log (atomSize D R n)) at ha
  linarith only [ha, hh]

theorem safeBudget_limit (hv : Tendsto (atomSize D R) atTop atTop) (hp : 0 < p)
    (hw : FitsCutoff D R p) :
    Tendsto (safeBudget D R p) atTop (𝓝 (robustShare p)) := by
  refine tendsto_order.mpr ⟨fun d hd => ?_, fun _ he =>
    Eventually.of_forall fun _ => (min_le_left _ _).trans_lt he⟩
  obtain ⟨b, hb, hb'⟩ := exists_between (max_lt hd (robustShare_mem hp).1)
  obtain ⟨hl, hr⟩ := max_lt_iff.mp hb
  exact (inward_room hv hp hl (hw b ⟨hr, hb'⟩)).mono fun _ hn => lt_min hd hn

theorem safeBudget_bound (hv : Tendsto (atomSize D R) atTop atTop) (p : ℝ) :
    ∀ᶠ n in atTop, safeBudget D R p n * Real.sqrt (2 * Real.log (atomSize D R n)) ≤
      inward (Real.sqrt (p / 2)) (time (D n)) := by
  filter_upwards [hv.eventually (eventually_gt_atTop 1)] with n hn
  exact (le_div_iff₀ (Real.sqrt_pos.2 (mul_pos zero_lt_two (Real.log_pos hn)))).mp
    (min_le_right _ _)

theorem FitsCutoff.iff_limit (hp : 0 < p)
    (hl : Tendsto (fun n => Real.log (atomSize D R n) / Real.log (time (D n))) atTop (𝓝 K)) :
    FitsCutoff D R p ↔ robustShare p ^ 2 * K ≤ p / 4 := by
  have hb := (robustShare_mem hp).1
  have ht (n : ℕ) : 0 < Real.log (time (D n)) := by
    apply Real.log_pos
    unfold time
    linarith only [strength_nonneg (D n)]
  constructor
  · intro hw
    by_contra! he
    have hh : Tendsto (fun x : ℝ => x ^ 2 * K) (𝓝 (robustShare p))
        (𝓝 (robustShare p ^ 2 * K)) := (tendsto_id.pow 2).mul_const _
    obtain ⟨d, hd, h₁, h₂⟩ := (Eventually.and (eventually_gt_nhds hb)
      (hh.eventually (lt_mem_nhds he))).exists_lt
    refine h₂.not_ge (le_of_tendsto (hl.const_mul (d ^ 2)) ?_)
    filter_upwards [hw d ⟨h₁, hd⟩] with n hn
    rw [← mul_div_assoc, div_le_iff₀ (ht n)]
    exact hn
  intro hk c hc
  have he : c ^ 2 * K < p / 4 := by
    rcases le_or_gt K 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h).trans_lt (by positivity)
    have hh := pow_lt_pow_left₀ hc.2 hc.1.le (by decide : 2 ≠ 0)
    exact (mul_lt_mul_of_pos_right hh h).trans_le hk
  filter_upwards [(hl.const_mul (c ^ 2)).eventually (gt_mem_nhds he)] with n hn
  rw [← mul_div_assoc, div_lt_iff₀ (ht n)] at hn
  exact hn.le

theorem safeBudget_eq (hv : Tendsto (atomSize D R) atTop atTop) (hp : 0 < p)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
    (hk : K * robustShare p ^ 2 < p / 4) :
    ∀ᶠ n in atTop, safeBudget D R p n = robustShare p := by
  have hh : Tendsto (fun x : ℝ => K * x ^ 2) (𝓝 (robustShare p))
      (𝓝 (K * robustShare p ^ 2)) := (tendsto_id.pow 2).const_mul _
  obtain ⟨d, hd, he⟩ := (hh.eventually (gt_mem_nhds hk)).exists_gt
  have ha : ∀ᶠ n in atTop, d ^ 2 * Real.log (atomSize D R n) ≤
      p / 4 * Real.log (time (D n)) := by
    filter_upwards [hu] with n hn
    have ht : 1 ≤ time (D n) := by unfold time; linarith only [strength_nonneg (D n)]
    refine (mul_le_mul_of_nonneg_left hn (sq_nonneg d)).trans ?_
    rw [← mul_assoc, mul_comm (d ^ 2)]
    exact mul_le_mul_of_nonneg_right he.le (Real.log_nonneg ht)
  exact (inward_room hv hp hd ha).mono fun _ hi => min_eq_left hi.le

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Tendsto (atomSize D (adjustedAtom D R S)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hp : 0 < p) (hw : FitsCutoff D R p)
include hx hd ht hg hs hp hw

theorem safe_guarantee (hc : c < leastGap p) :
    ∀ᶠ n in atTop,
      c < decisionGap P D Y R S p n (safeCut D Y R p n) / priceUnit D R p n ∧
      decisionGap P D Y R S p n (safeCut D Y R p n) ≤ rewardDistance P D Y R S p n := by
  obtain ⟨_, hK, hu⟩ := hw.bound hp
  have hv := (polynomial_atoms ht hg hs hu).1.grows
  exact hard_guarantee hx hd ht hg hs hK hu hp (safeBudget_limit hv hp hw)
    (safeBudget_bound hv p) hc

theorem safe_sharp_iff :
    Tendsto (fun n => decisionGap P D Y R S p n (safeCut D Y R p n) /
      priceUnit D R p n) atTop (𝓝 (leastGap p)) ↔
    Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 (leastPrice p)) := by
  obtain ⟨_, hK, hu⟩ := hw.bound hp
  have hv := (polynomial_atoms ht hg hs hu).1.grows
  exact hard_sharp_iff hx hd ht hg hs hK hu hp (safeBudget_limit hv hp hw)
    (safeBudget_bound hv p)

end Rati.SLT.DiscountProbe.Local
