/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveRisk
import RatiSLT.EffectAverage

/-! # Attaining the largest effect on the mean risks -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection
variable {B S : ℕ → ℝ} {R : ℕ → Ω → ℝ} {a b ρ : ℝ}

theorem policyAverage_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (hr : ∀ n, Measurable (R n)) (hr' : ∀ᶠ n in atTop, ∀ ω, 0 ≤ R n ω) :
    Tendsto (fun n => policyAverage P D Y n (R n) (S n)) atTop (𝓝 (gaussianEffect c)) :=
  ((relativeMean_calibration hx hd ht hr hr' hs).1 c hc.le).mpr he

def bestPolicyMean (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (b ρ : ℝ) :=
  ⨆ R : {R : Ω → ℝ // Allowed b R}, policyMean P D Y n R.val ρ

theorem policy_sandwich (hx : IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ i, |D n i| ≤ 1) (ht : 1 ≤ strength (D n))
    (hb : 0 ≤ b) (hs : 0 ≤ ρ) :
    policyMean P D Y n (thresholdNull P D Y n b) ρ ≤ bestPolicyMean P D Y n b ρ ∧
      bestPolicyMean P D Y n b ρ ≤ upperEffect P D Y n b ρ := by
  let R : {R : Ω → ℝ // Allowed b R} := ⟨_, threshold_allowed hx hb⟩
  let _ : Nonempty {R : Ω → ℝ // Allowed b R} := ⟨R⟩
  let f := fun R : {R : Ω → ℝ // Allowed b R} => policyMean P D Y n R.val ρ
  have hu (R) : f R ≤ upperEffect P D Y n b ρ := policy_le hx hd ht hb R.property hs
  have hh : BddAbove (range f) := ⟨_, forall_mem_range.mpr hu⟩
  exact ⟨le_ciSup hh R, ciSup_le hu⟩

theorem upper_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (ha : 0 < a) (hw : Tendsto (fun n => adaptiveScale (root (D n) * B n)) atTop (𝓝 a)) :
    Tendsto (fun n => upperEffect P D Y n (B n) (S n)) atTop (𝓝 (c / (2 * a + c))) := by
  have hm := minimumRisk_along hx hd ht (A := fun n => root (D n) * B n)
    (hb.mono fun n hn => mul_nonneg (root_pos _).le hn) hw
  exact he.div ((hm.const_mul 2).add he) (by positivity)

theorem best_policy_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (ha : 0 < a) (hw : Tendsto (fun n => adaptiveScale (root (D n) * B n)) atTop (𝓝 a)) :
    Tendsto (fun n => policyMean P D Y n (thresholdNull P D Y n (B n)) (S n))
      atTop (𝓝 (c / (2 * a + c))) ∧
    Tendsto (fun n => bestPolicyMean P D Y n (B n) (S n)) atTop (𝓝 (c / (2 * a + c))) := by
  have hu := upper_limit hx hd ht hc he hb ha hw
  have ht' := time_top (n := id) ht
  have hS : Tendsto S atTop (𝓝 0) :=
    (he.div_atTop ht').congr fun n => mul_div_cancel_left₀ _ (time_pos _).ne'
  have hv : Tendsto (fun n => S n * (1 + 2 * allowance (time (D n)))) atTop (𝓝 0) := by
    have hh := he.mul (allowance_zero.comp ht')
    rw [mul_zero] at hh
    refine hh.congr fun n => ?_
    simp only [Function.comp_apply, id_eq]
    field_simp [(time_pos (D n)).ne']
  have hl := hu.sub hv
  rw [sub_zero] at hl
  have h₁ := ((ht.eventually (eventually_ge_atTop 1)).and (hb.and hs)).mono
    fun n hn => policy_sandwich (hx n) (hd n) hn.1 hn.2.1 hn.2.2
  have h₂ : ∀ᶠ n in atTop, upperEffect P D Y n (B n) (S n) -
      S n * (1 + 2 * allowance (time (D n))) ≤
        policyMean P D Y n (thresholdNull P D Y n (B n)) (S n) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1), hb, hs,
      hS.eventually (ge_mem_nhds zero_lt_one)] with n hn hbn hsn hsn'
    exact sub_le_comm.mp (threshold_error (hx n) (hd n) hn hbn hsn hsn')
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu h₂
      (h₁.mono fun _ h => h.1.trans h.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ((h₂.and h₁).mono fun _ h =>
      h.1.trans h.2.1) (h₁.mono fun _ h => h.2)⟩

theorem finite_budget (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (ha : 0 ≤ a) (hw : Tendsto (fun n => root (D n) * B n) atTop (𝓝 a)) :
    Tendsto (fun n => policyMean P D Y n (thresholdNull P D Y n (B n)) (S n))
      atTop (𝓝 (adaptiveEffect c a)) ∧
    Tendsto (fun n => bestPolicyMean P D Y n (B n) (S n)) atTop (𝓝 (adaptiveEffect c a)) :=
  best_policy_limit hx hd ht hs hc he hb (zero_lt_one.trans (adaptiveScale_mem ha).1)
    ((adaptiveScale_continuous a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hw, hb.mono fun _ hn => mul_nonneg (root_pos _).le hn⟩))

theorem large_budget (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (hw : Tendsto (fun n => root (D n) * B n) atTop atTop) :
    Tendsto (fun n => policyMean P D Y n (thresholdNull P D Y n (B n)) (S n))
      atTop (𝓝 (c / (2 + c))) ∧
    Tendsto (fun n => bestPolicyMean P D Y n (B n) (S n)) atTop (𝓝 (c / (2 + c))) := by
  simpa only [mul_one] using best_policy_limit hx hd ht hs hc he hb zero_lt_one
    (adaptiveScale_top.comp hw)

end Rati.SLT.DiscountProbe.Local
