/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreRule

/-! # A fixed score threshold attains the asymptotic optimum -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection
variable {B S : ℕ → ℝ} {R : ℕ → Ω → ℝ} {a b ρ : ℝ}

theorem score_selected (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (ha : 0 ≤ a) (hw : Tendsto (fun n => root (D n) * B n) atTop (𝓝 a)) :
    Tendsto (fun n => selectedRisk P D Y n (scoreRule D Y n a (B n))) atTop
      (𝓝 (adaptiveScale a)) := by
  let m := fun n => minimumRisk P D Y n (root (D n) * B n)
  let v := fun n => selectedRisk P D Y n (scoreRule D Y n a (B n))
  let k := 1 / ((a + 1) * Real.exp (1 / 2) + 1)
  have hk : 0 < k := by unfold k; positivity
  have h₀ : ∀ᶠ n in atTop, 0 ≤ root (D n) * B n :=
    hb.mono fun _ hn => mul_nonneg (root_pos _).le hn
  have hm : Tendsto m atTop (𝓝 (adaptiveScale a)) :=
    minimumRisk_along hx hd ht h₀
      ((adaptiveScale_continuous a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hw, h₀⟩))
  have hh := ((tendsto_const_nhds (x := 64 * errorCoeff * Real.sqrt 2)).div_atTop
    (time_top (n := id) ht)).add (hm.sub_const (adaptiveScale a)).abs
  rw [sub_self, abs_zero, add_zero] at hh
  have he : Tendsto (fun n => (v n - m n) * k) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hh
    · filter_upwards [hb] with n hn
      exact mul_nonneg (sub_nonneg.mpr (minimumRisk_le (hx n) hn (score_allowed (hx n) a hn))) hk.le
    filter_upwards [hb, hw.eventually (ge_mem_nhds (lt_add_one a))] with n hn hn'
    exact score_error (hx n) (hd n) a hn hn'
  have hl := (he.div_const k).add hm
  rw [zero_div, zero_add] at hl
  exact hl.congr fun n => by rw [mul_div_cancel_right₀ _ hk.ne', sub_add_cancel]

theorem policy_bounds_along (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n))
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c)) :
    (∀ᶠ n in atTop, ModelEffect.Bounds (∫ ω, policyCost D Y n (R n) 0 ω ∂P)
      (∫ ω, policyCost D Y n (R n) (S n) ω ∂P)
      (∫ ω, inclusion D Y n (R n) ω ∂P) (S n) (allowance (time (D n)))) ∧
    Tendsto (fun n => S n * (1 + 2 * allowance (time (D n)))) atTop (𝓝 0) := by
  constructor
  · filter_upwards [ht.eventually (eventually_ge_atTop 1), hb, hr, hs] with n hn hb' hr' hs'
    exact policy_bounds (hx n) (hd n) hn hb' hr' hs'
  have hl := he.mul (allowance_zero.comp (time_top (n := id) ht))
  rw [mul_zero] at hl
  refine hl.congr fun n => ?_
  simp only [Function.comp_apply, id_eq]
  field_simp [(time_pos (D n)).ne']

theorem policyMean_limit_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n)) (ha : 0 < a) :
    Tendsto (fun n => policyMean P D Y n (R n) (S n)) atTop (𝓝 (c / (2 * a + c))) ↔
      Tendsto (fun n => selectedRisk P D Y n (R n)) atTop (𝓝 a) := by
  obtain ⟨h, hu'⟩ := policy_bounds_along hx hd ht hb hr hs he
  rw [show c / (2 * a + c) = c * a⁻¹ / (2 + c * a⁻¹) by field_simp]
  refine (ModelEffect.small_limit_iff h hu' hc he (inv_pos.mpr ha).le).trans ?_
  constructor
  · intro hv
    have hu := hv.inv₀ (inv_pos.mpr ha).ne'
    rw [inv_inv] at hu
    refine hu.congr' ?_
    filter_upwards [hr] with n hn
    rw [inv_inv, selectedRisk_eq P D Y n (fun ω => (hn.2 ω).1)]
  intro hv
  refine (hv.inv₀ ha.ne').congr' ?_
  filter_upwards [hr] with n hn
  rw [selectedRisk_eq P D Y n (fun ω => (hn.2 ω).1)]

theorem policyMean_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n)) (ha : 0 < a)
    (hv : Tendsto (fun n => selectedRisk P D Y n (R n)) atTop (𝓝 a)) :
    Tendsto (fun n => policyMean P D Y n (R n) (S n)) atTop (𝓝 (c / (2 * a + c))) := by
  exact (policyMean_limit_iff hx hd ht hs hc he hb hr ha).mpr hv

/-- For a convergent finite scaled cap, the score threshold attains
exactly the same limiting mean effect as the best policy. -/
theorem score_optimal (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, 0 ≤ B n)
    (ha : 0 ≤ a) (hw : Tendsto (fun n => root (D n) * B n) atTop (𝓝 a)) :
    Tendsto (fun n => policyMean P D Y n (scoreRule D Y n a (B n)) (S n))
      atTop (𝓝 (adaptiveEffect c a)) ∧
    Tendsto (fun n => bestPolicyMean P D Y n (B n) (S n) -
      policyMean P D Y n (scoreRule D Y n a (B n)) (S n)) atTop (𝓝 0) := by
  have h := policyMean_limit hx hd ht hs hc he hb
    (hb.mono fun n hn => score_allowed (hx n) a hn) (zero_lt_one.trans (adaptiveScale_mem ha).1)
    (score_selected hx hd ht hb ha hw)
  change Tendsto _ _ (𝓝 (adaptiveEffect c a)) at h
  exact ⟨h, by simpa only [sub_self] using (finite_budget hx hd ht hs hc he hb ha hw).2.sub h⟩

end Rati.SLT.DiscountProbe.Local
