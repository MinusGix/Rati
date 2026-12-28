/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Extraction
import Rati.Learning.TwoPointLoss
import RatiSLT.ProbeInformation

/-!
# Estimation risk in a finite discount experiment

In the known-mismatch model the scalar signal is the reward itself.
We compare *expected squared loss of a point estimate* uniformly over
truths with the previously studied posterior cost at a fixed truth.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} {u v : ℝ}

/-- One channel for the joint observation of all actions. -/
def probeChannel (d : ι → ℝ) : Channel ℝ (ι → Bool) ℝ :=
  Channel.piProd (Yf := fun _ => Bool) (fun i => ⟨fun u => choice (d i * u)⟩)

theorem probeChannel_apply (d : ι → ℝ) (u : ℝ) (x : ι → Bool) :
    probeChannel d u x = likelihood d x u := rfl

theorem channel_sample (d : ι → ℝ) (u : ℝ) :
    IsProbeSample (probeChannel d u).toPMF.toMeasure d u (fun i x => x i) := by
  change IsProbeSample (ProbDist.pi (Y := fun _ : ι => Bool)
    (fun i => choice (d i * u))).toPMF.toMeasure d u _
  rw [ProbDist.pi_toMeasure]
  exact ⟨fun i => measurePreserving_eval _ i,
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)⟩

theorem probeChannel_kl (d : ι → ℝ) (u v : ℝ) :
    klDiv (probeChannel d u) (probeChannel d v) = divergence d u v :=
  klDiv_pi (Y := fun _ : ι => Bool) (p := fun i => choice (d i * u))
    (q := fun i => choice (d i * v)) (fun _ _ _ => (choice_pos _ _).ne')

theorem score_mean (d : ι → ℝ) (u : ℝ) :
    (probeChannel d u).expect (score d u) = 0 := by
  rw [← ProbDist.integral_toPMF]
  unfold score
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  exact sum_eq_zero (fun i _ => (channel_sample d u).term_mean i)

theorem score_square_mean (d : ι → ℝ) (u : ℝ) :
    (probeChannel d u).expect (fun x => score d u x ^ 2) = information d u := by
  rw [← ProbDist.integral_toPMF]
  exact (channel_sample d u).score_moment.2

def risk (d : ι → ℝ) (est : (ι → Bool) → ℝ) (u : ℝ) :=
  (probeChannel d u).expect fun x => (est x - u) ^ 2

/-- Two opposite rewards remain hard to distinguish whenever their
squared size times the design strength is small. -/
theorem probe_tv_bound (hd : ∀ i, |d i| ≤ 1) {h : ℝ} (hh : |h| ≤ 1) :
    tvDist (probeChannel d (-h)) (probeChannel d h) ^ 2 ≤ strength d * h ^ 2 := by
  have hp := pinsker_ineq (probeChannel d (-h)) (probeChannel d h)
    (fun x _ => (likelihood_pos d x h).ne')
  rw [probeChannel_kl] at hp
  have hb := (divergence_bounds hd (by simpa using hh : |-h| ≤ 1) hh).2
  linarith only [hp, hb]

theorem pair_risk_lower (hd : ∀ i, |d i| ≤ 1) {h : ℝ} (hh : |h| ≤ 1)
    (hsmall : strength d * h ^ 2 ≤ 1 / 4) (est : (ι → Bool) → ℝ) :
    h ^ 2 / 2 ≤ max (risk d est (-h)) (risk d est h) := by
  have htv : tvDist (probeChannel d (-h)) (probeChannel d h) ≤ 1 / 2 := by
    nlinarith [(probe_tv_bound hd hh).trans hsmall]
  refine le_trans ?_ (two_point_square_loss (probeChannel d (-h)) (probeChannel d h) (-h) h est)
  rw [show (-h - h) ^ 2 / 4 = h ^ 2 by ring]
  nlinarith only [mul_le_mul_of_nonneg_left htv (sq_nonneg h)]

/-- A finite-sample lower bound against any fixed upper bound on the
strength. The same h works simultaneously for every estimator. -/
theorem fixed_pair_lower (hd : ∀ i, |d i| ≤ 1) {B : ℝ} (hB : strength d ≤ B)
    (est : (ι → Bool) → ℝ) :
    let h := Real.sqrt (1 / (4 * (1 + B)))
    1 / (8 * (1 + B)) ≤ max (risk d est (-h)) (risk d est h) := by
  have hb := (strength_nonneg d).trans hB
  let h := Real.sqrt (1 / (4 * (1 + B)))
  have he : h ^ 2 = 1 / (4 * (1 + B)) := Real.sq_sqrt (by positivity)
  have hh : |h| ≤ 1 := abs_le_of_sq_le_sq (by
    rw [he, div_le_iff₀ (by positivity)]
    linarith) zero_le_one
  have hs : strength d * h ^ 2 ≤ 1 / 4 := by
    rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ (pair_risk_lower hd hh hs est)
  rw [he]
  exact le_of_eq (by field_simp; norm_num)

/-- Minimax lower bound. The two parameters can depend on the design,
but are fixed before the estimator is chosen. -/
theorem minimax_lower (hd : ∀ i, |d i| ≤ 1) :
    ∃ h ∈ Icc (0:ℝ) 1, ∀ est : (ι → Bool) → ℝ,
      1 / (8 * (1 + strength d)) ≤ max (risk d est (-h)) (risk d est h) := by
  have hb := strength_nonneg d
  refine ⟨Real.sqrt (1 / (4 * (1 + strength d))), ⟨by positivity, ?_⟩,
    fun est => fixed_pair_lower hd le_rfl est⟩
  rw [Real.sqrt_le_iff]
  exact ⟨zero_le_one, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- Log likelihood with a quadratic penalty. The penalty also makes the
empty experiment well behaved. -/
def objective (d : ι → ℝ) (x : ι → Bool) (v : ℝ) :=
  Real.log (likelihood d x v) - v ^ 2 / 2

omit [DecidableEq ι] in
private theorem exists_estimate (d : ι → ℝ) (x : ι → Bool) :
    ∃ v ∈ Icc (-1 : ℝ) 1, IsMaxOn (objective d x) (Icc (-1 : ℝ) 1) v := by
  have hc : Continuous (objective d x) := by
    unfold objective
    exact ((continuous_likelihood d x).log fun v => (likelihood_pos d x v).ne').sub
      (by fun_prop)
  exact isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hc.continuousOn

/-- One estimator, chosen without knowing the true signal. -/
def estimate (d : ι → ℝ) (x : ι → Bool) : ℝ := (exists_estimate d x).choose

omit [DecidableEq ι] in
theorem estimate_mem (d : ι → ℝ) (x : ι → Bool) : |estimate d x| ≤ 1 :=
  abs_le.mpr (exists_estimate d x).choose_spec.1

theorem curvature_le_half : curvature ≤ 1 / 2 :=
  div_le_div_of_nonneg_right
    (inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _))) (by norm_num)

omit [DecidableEq ι] in
theorem estimate_score_bound (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) (x : ι → Bool) :
    (curvature * (1 + strength d)) ^ 2 * (estimate d x - u) ^ 2 ≤
      (score d u x - u) ^ 2 := by
  let v := estimate d x
  have hb : Real.log (likelihood d x u) - u ^ 2 / 2 ≤
      Real.log (likelihood d x v) - v ^ 2 / 2 :=
    (exists_estimate d x).choose_spec.2 (abs_le.mp hu)
  have he := congrArg Real.log (likelihood_ratio d x u v)
  rw [Real.log_div (likelihood_pos _ _ _).ne' (likelihood_pos _ _ _).ne', Real.log_exp] at he
  have hl := (divergence_bounds hd hu (estimate_mem d x)).1
  have hc := mul_le_mul_of_nonneg_right curvature_le_half (sq_nonneg (v - u))
  have hstep : curvature * (1 + strength d) * (v - u) ^ 2 ≤ (score d u x - u) * (v - u) := by
    change curvature * strength d * (v - u) ^ 2 ≤ divergence d u v at hl
    linarith only [hb, he, hl, hc]
  have hk := curvature_pos
  have hB := strength_nonneg d
  by_cases hv : v - u = 0
  · change _ * (v - u) ^ 2 ≤ _
    rw [hv, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact sq_nonneg _
  apply (mul_le_mul_iff_left₀ (sq_pos_of_ne_zero hv)).mp
  convert pow_le_pow_left₀ (by positivity) hstep 2 using 1 <;> unfold v <;> ring

/-- Risk upper bound uniform in the scalar signal. Together with
`minimax_lower` this gives order 1/(1+B) for point estimation. -/
theorem estimate_risk_upper (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) :
    risk d (estimate d) u ≤ 1 / (curvature ^ 2 * (1 + strength d)) := by
  have h := (probeChannel d u).expect_mono (estimate_score_bound hd hu)
  have hsq : (probeChannel d u).expect (fun x => (score d u x - u) ^ 2) =
      information d u + u ^ 2 := by
    simp_rw [sub_sq]
    rw [ProbDist.expect_add, ProbDist.expect_sub, ProbDist.expect_mul_const,
      ProbDist.expect_const_mul, score_mean, score_square_mean, ProbDist.expect_const]
    ring
  rw [ProbDist.expect_const_mul, hsq] at h
  have hu' : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hk := curvature_pos
  have hB := strength_nonneg d
  have hp : 0 < (curvature * (1 + strength d)) ^ 2 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  refine h.trans ((add_le_add (information_le_strength d u) hu').trans_eq ?_)
  field_simp
  ring

/-- A single estimator works at all truths exactly when the strength
diverges. The necessity direction only assumes pointwise convergence
at each fixed reward. -/
theorem consistent_estimator_iff (D : Design) (hd : ∀ n i, |D n i| ≤ 1) :
    (∃ est : (n : ℕ) → (Fin n → Bool) → ℝ, ∀ u : ℝ, |u| ≤ 1 →
      Tendsto (fun n => risk (D n) (est n) u) atTop (𝓝 0)) ↔
      Tendsto (fun n => strength (D n)) atTop atTop := by
  constructor
  · rintro ⟨est, he⟩
    refine tendsto_atTop.mpr fun B => ?_
    let C := max 0 B
    have hc : 0 ≤ C := le_max_left _ _
    let h := Real.sqrt (1 / (4 * (1 + C)))
    have hh : |h| ≤ 1 := by
      unfold h
      rw [abs_of_nonneg (by positivity), Real.sqrt_le_iff]
      exact ⟨zero_le_one, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    have hlim := (he (-h) (by simpa using hh)).max (he h hh)
    rw [max_self] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds
      (show (0:ℝ) < 1 / (8 * (1 + C)) by positivity))] with n hn
    exact (le_max_right _ _).trans (le_of_not_ge fun hB =>
      hn.not_ge (fixed_pair_lower (hd n) hB (est n)))
  · intro hB
    refine ⟨fun n => estimate (D n), fun u hu => ?_⟩
    have hk := curvature_pos
    have ht := ((tendsto_atTop_add_const_left _ 1 hB).const_mul_atTop
      (show 0 < curvature ^ 2 by positivity)).inv_tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
    · exact fun n => sum_nonneg fun _ _ =>
        mul_nonneg ((probeChannel (D n) u).nonneg _) (sq_nonneg _)
    · intro n
      simpa only [one_div, Pi.inv_apply] using estimate_risk_upper (hd n) hu

/-- Risk for estimating the reward x when actions depend on x*y. -/
def rewardRisk (d : ι → ℝ) (est : (ι → Bool) → ℝ) (x y : ℝ) :=
  (probeChannel d (x * y)).expect fun a => (est a - x) ^ 2

/-- The exact minimax squared loss for the latent model is one. The
extreme rewards induce identical laws at amplitude zero. -/
theorem latent_minimax (d : ι → ℝ) :
    (∀ est, 1 ≤ max (rewardRisk d est (-1) 0) (rewardRisk d est 1 0)) ∧
    (∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 → rewardRisk d (fun _ => 0) x y ≤ 1) := by
  constructor
  · intro est
    have hl := two_point_square_loss (probeChannel d 0) (probeChannel d 0) (-1) 1 est
    norm_num only [tvDist_self, sub_zero, mul_one] at hl
    simp only [rewardRisk, mul_zero]
    exact le_trans (by norm_num) hl
  · intro x y hx _
    rw [rewardRisk, ProbDist.expect_const]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- Even a randomized rule with arbitrary finite reports cannot evade
the two-point lower bound. -/
theorem randomized_pair_lower {A : Type*} [Fintype A] (hd : ∀ i, |d i| ≤ 1)
    {h : ℝ} (hh : |h| ≤ 1) (hsmall : strength d * h ^ 2 ≤ 1 / 4)
    (rule : Channel (ι → Bool) A ℝ) (report : A → ℝ) :
    h ^ 2 / 2 ≤ max
      ((probeChannel d (-h)).expect fun x => (rule x).expect fun a => (report a - -h) ^ 2)
      ((probeChannel d h).expect fun x => (rule x).expect fun a => (report a - h) ^ 2) := by
  have htv : tvDist (probeChannel d (-h)) (probeChannel d h) ≤ 1 / 2 := by
    nlinarith [(probe_tv_bound hd hh).trans hsmall]
  refine le_trans ?_ (two_point_square_loss_rand (probeChannel d (-h))
    (probeChannel d h) (-h) h rule report)
  rw [show (-h - h) ^ 2 / 4 = h ^ 2 by ring]
  nlinarith only [mul_le_mul_of_nonneg_left htv (sq_nonneg h)]

end Rati.SLT.DiscountProbe
