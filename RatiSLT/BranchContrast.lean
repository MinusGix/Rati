/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BranchShift

/-! # Contrasts that survive cancellation of the first term

Use the scale of the signed shift to see the leading difference
between the full reward law and the direct branch law. The choice
of scale can depend on the speed of approach to the tie.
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
variable {b : ℝ} {a : ℕ → ℝ}

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem branch_cut (hp : 0 ≤ p) (hb : b ∈ Icc (0 : ℝ) 1) :
    let G := fun n => eventScore D Y (adjustedAtom D R S) n (b ^ 2)
    Tendsto (fun n => massShare P (branchWeight D Y R S p n) (G n)) atTop (𝓝 (b ^ (p + 1))) := by
  have h₂ : b ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hb.1 hb.2⟩
  have he : (b ^ 2) ^ ((p + 1) / 2) = b ^ (p + 1) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hb.1, mul_div_cancel₀ _ two_ne_zero]
  have hh := (branch_score_law hx hd ht h hs hp).limit_iff (a := fun _ => b ^ 2) h₂
  rw [he] at hh
  exact hh.mpr (by simp only [clipUnit_eq h₂, tendsto_const_nhds])

theorem branch_contrast (hp : 0 < p) (hb : b ∈ Icc (0 : ℝ) 1)
    (ha : Tendsto (fun n => branchShift P D Y R S p n / a n) atTop (𝓝 c)) :
    let G := fun n => eventScore D Y (adjustedAtom D R S) n (b ^ 2)
    Tendsto (fun n => (massShare P (fullReport D Y R S p n) (G n) -
      massShare P (branchWeight D Y R S 0 n) (G n)) / a n)
      atTop (𝓝 (c * (b ^ (p + 1) - b))) := by
  intro G
  have hm := (score_tracks hx hd (h.window ht) id (Set.univ : Set ℝ)).measurable
  have hz := branch_cut hx hd ht h hs le_rfl hb
  simp only [zero_add, Real.rpow_one] at hz
  refine (ha.mul ((branch_cut hx hd ht h hs hp.le hb).sub hz)).congr' ?_
  filter_upwards [branch_change_events hx hd ht h hs hp] with n hn
  rw [hn (G n) (measurableSet_le (hm _) measurable_const), div_mul_eq_mul_div]

theorem branch_contrast_tv (hp : 0 < p) (ha' : ∀ᶠ n in atTop, 0 ≤ a n)
    (ha : Tendsto (fun n => branchShift P D Y R S p n / a n) atTop (𝓝 c)) :
    Tendsto (fun n => reportTV P (fullReport D Y R S p n) (branchWeight D Y R S 0 n) / a n)
      atTop (𝓝 (|c| * powerTV (p + 1))) := by
  have hh := (branch_lorenz hx hd ht h hs le_rfl hp).tv (by linarith)
  rw [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num), zero_add, div_one] at hh
  refine (ha.abs.mul hh).congr' ?_
  filter_upwards [branch_change hx hd ht h hs hp, ha'] with n hn hv
  rw [hn.2, abs_div, abs_of_nonneg hv, div_mul_eq_mul_div, reportTV_comm]

theorem higher_shift (hp : 0 < p) (hpq : p < q) (hc : 0 < c) (hl : Tendsto S atTop (𝓝 c)) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => branchShift P D Y R S q n / w n ^ p) atTop (𝓝 0) := by
  intro w
  have hr := (cutoffWidth_zero ht h).rpow_const (Or.inr (sub_pos.mpr hpq).le)
  rw [Real.zero_rpow (sub_pos.mpr hpq).ne'] at hr
  have hh := (branch_shift hx hd ht h hs (hp.trans hpq) hc hl).mul hr
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [cutoff_valid ht h hs] with n hn
  rw [Real.rpow_sub hn.1.1, ← mul_div_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn.1.1 q).ne']

theorem reward_power_contrast (hp : 0 < p) (hpq : p < q) (hc : 0 < c)
    (hl : Tendsto S atTop (𝓝 c)) (hb : b ∈ Icc (0 : ℝ) 1) :
    let w := cutoffWidth D (adjustedAtom D R S)
    let G := fun n => eventScore D Y (adjustedAtom D R S) n (b ^ 2)
    Tendsto (fun n => (massShare P (fullReport D Y R S q n) (G n) -
      massShare P (fullReport D Y R S p n) (G n)) / w n ^ p)
      atTop (𝓝 ((p - c) / ((p + 1) * c) * (b - b ^ (p + 1)))) := by
  have ha := branch_contrast hx hd ht h hs hp hb (branch_shift hx hd ht h hs hp hc hl)
  have hv := branch_contrast hx hd ht h hs (hp.trans hpq) hb
    (higher_shift hx hd ht h hs hp hpq hc hl)
  have hh := hv.sub ha
  simpa only [zero_mul, zero_sub, ← sub_div, sub_sub_sub_cancel_right, ← mul_neg,
    neg_sub] using hh

theorem reward_power_tv (hp : 0 < p) (hpq : p < q) (hc : 0 < c)
    (hl : Tendsto S atTop (𝓝 c)) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => reportTV P (fullReport D Y R S p n) (fullReport D Y R S q n) / w n ^ p)
      atTop (𝓝 (|(p - c) / ((p + 1) * c)| * powerTV (p + 1))) := by
  intro w
  have hw : ∀ᶠ n in atTop, 0 ≤ w n ^ p :=
    (cutoff_valid ht h hs).mono fun _ hn => (Real.rpow_pos_of_pos hn.1.1 _).le
  have ha := branch_contrast_tv hx hd ht h hs hp hw (branch_shift hx hd ht h hs hp hc hl)
  have hv := branch_contrast_tv hx hd ht h hs (hp.trans hpq) hw
    (higher_shift hx hd ht h hs hp hpq hc hl)
  rw [abs_zero, zero_mul] at hv
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [(branch_leading hx hd ht h hs le_rfl).1.sampling, hs, original_pos h hs, hw,
    Metric.tendsto_nhds.mp ha _ (half_pos he), Metric.tendsto_nhds.mp hv _ (half_pos he)]
    with n hn hi hr h₀ h₁ h₂
  rw [Real.dist_eq, sub_zero] at h₂
  have hh := (reward_weight (hx n) hr.le hi hp.le).tv_distance
    (reward_weight (hx n) hr.le hi (hp.trans hpq).le) hn
  have hj := div_le_div_of_nonneg_right hh h₀
  rw [← abs_of_nonneg h₀] at hj
  rw [← abs_div, sub_div, abs_of_nonneg h₀] at hj
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add ?_ h₁).trans_eq (add_halves _))
  rw [Real.dist_eq]
  exact hj.trans_lt ((le_abs_self _).trans_lt h₂)

/-- At the tie, a drift of order w^(q-p) competes with the q-th power. -/
theorem reward_power_boundary (hp : 0 < p) (hpq : p < q) (hl : Tendsto S atTop (𝓝 p))
    (ha : Tendsto (fun n => (p - S n) / cutoffWidth D (adjustedAtom D R S) n ^ (q - p))
      atTop (𝓝 c)) (hb : b ∈ Icc (0 : ℝ) 1) :
    let w := cutoffWidth D (adjustedAtom D R S)
    let G := fun n => eventScore D Y (adjustedAtom D R S) n (b ^ 2)
    Tendsto (fun n => (massShare P (fullReport D Y R S q n) (G n) -
      massShare P (fullReport D Y R S p n) (G n)) / w n ^ q)
      atTop (𝓝 (c / ((p + 1) * p) * (b - b ^ (p + 1)) -
        (q - p) / ((q + 1) * p) * (b - b ^ (q + 1)))) := by
  intro w G
  have ha' : Tendsto (fun n => branchShift P D Y R S p n / w n ^ q)
      atTop (𝓝 (c / ((p + 1) * p))) := by
    refine (branch_shift_limit hx hd ht h hs hp hp hl ha).congr' ?_
    filter_upwards [cutoff_valid ht h hs] with n hn
    rw [← Real.rpow_add hn.1.1, sub_add_cancel]
  have h₁ := branch_contrast hx hd ht h hs hp hb ha'
  have h₂ := branch_contrast hx hd ht h hs (hp.trans hpq) hb
    (branch_shift hx hd ht h hs (hp.trans hpq) hp hl)
  have hh := h₂.sub h₁
  rw [show (q - p) / ((q + 1) * p) * (b ^ (q + 1) - b) -
    c / ((p + 1) * p) * (b ^ (p + 1) - b) = c / ((p + 1) * p) * (b - b ^ (p + 1)) -
      (q - p) / ((q + 1) * p) * (b - b ^ (q + 1)) by ring] at hh
  simpa only [G, w, ← sub_div, sub_sub_sub_cancel_right] using hh

end Rati.SLT.DiscountProbe.Local
