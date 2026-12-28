/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.Vanishing

/-!
# Prior sensitivity at the crossing

Under the density proportional to |x|^p |y|^q on the square the action
signal is still x*y. Swapping p and q preserves every marginal likelihood,
but can change whether the posterior learns the reward at zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open SingularLearningTheory MeasureTheory Filter ProbeRates
open scoped ENNReal Topology

/-- Density with respect to volume. Normalization cancels in posteriors. -/
def powerWeight (p q : ℝ) (w : W) := |w 0| ^ p * |w 1| ^ q

def powerPrior (p q : ℝ) := weightedPrior volume (powerWeight p q)

variable {p q r s : ℝ}

theorem powerWeight_nonneg (p q : ℝ) (w : W) : 0 ≤ powerWeight p q w := by
  unfold powerWeight
  positivity

theorem measurable_powerWeight (p q : ℝ) : Measurable (powerWeight p q) := by
  unfold powerWeight
  fun_prop

theorem powerPrior_pi (p q : ℝ) :
    powerPrior p q = Measure.pi fun i : Fin 2 => volume.withDensity fun x : ℝ =>
      ENNReal.ofReal (|x| ^ (![p,q] i)) := by
  rw [Measure.pi_withDensity_abs_rpow]
  simp [powerPrior, weightedPrior, powerWeight, Fin.prod_univ_two]

theorem powerPrior_finite (hp : 0 ≤ p) (hq : 0 ≤ q) : powerPrior p q box ≠ ⊤ := by
  rw [powerPrior_pi, box, Measure.pi_pi]
  refine ENNReal.prod_ne_top fun i _ => weighted_Icc_ne_top ?_ (by norm_num)
  fin_cases i <;> simp [hp, hq]

theorem weighted_powerPrior (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    weightedPrior (powerPrior p q) (powerWeight r s) = powerPrior (p + r) (q + s) := by
  unfold powerPrior weightedPrior
  rw [← withDensity_mul volume (measurable_powerWeight p q).ennreal_ofReal
    (measurable_powerWeight r s).ennreal_ofReal]
  congr 1
  funext w
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (powerWeight_nonneg _ _ _)]
  unfold powerWeight
  rw [Real.rpow_add_of_nonneg (abs_nonneg _) hp hr, Real.rpow_add_of_nonneg (abs_nonneg _) hq hs,
    mul_mul_mul_comm]

/-- Exponent and multiplicity of the product loss under a power prior. -/
def powerLambda (p q : ℝ) := min ((p + 1) / 2) ((q + 1) / 2)
def powerMult (p q : ℝ) : ℝ := if p = q then 2 else 1

theorem power_exponents (hp : 0 ≤ p) (hq : 0 ≤ q) :
    HasLLCExponentsOn (powerPrior p q) box (fun w => (w 0 * w 1 - 0) ^ 2)
      (powerLambda p q) (powerMult p q) := by
  let k : Fin 2 → ℕ := ![1,1]
  have hmin (i : Fin 2) (_ : 0 < k i) :
      powerLambda p q ≤ (![p,q] i + 1) / (2 * k i : ℝ) := by
    fin_cases i <;> simp [powerLambda, k]
  have hatt : ∃ i, 0 < k i ∧ (![p,q] i + 1) / (2 * k i : ℝ) = powerLambda p q := by
    rcases le_total p q with h | h
    · exact ⟨0, by simp [k], by simp [k, powerLambda, min_eq_left (by linarith :
        (p+1)/2 ≤ (q+1)/2)]⟩
    · exact ⟨1, by simp [k], by simp [k, powerLambda, min_eq_right (by linarith :
        (q+1)/2 ≤ (p+1)/2)]⟩
  have hm : ((Finset.univ.filter
      fun i => 0 < k i ∧ (![p,q] i + 1) / (2 * k i : ℝ) = powerLambda p q).card : ℝ) =
      powerMult p q := by
    simp only [Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]
    rcases lt_trichotomy p q with h | rfl | h
    · have he : (p+1)/2 < (q+1)/2 := by linarith
      norm_num [k, powerLambda, powerMult, h.ne, min_eq_left he.le, he.ne']
    · norm_num [k, powerLambda, powerMult]
    · have he : (q+1)/2 < (p+1)/2 := by linarith
      norm_num [k, powerLambda, powerMult, h.ne', min_eq_right he.le, he.ne']
  have h := hasLLCExponentsOn_weighted_monomial_support k ![p,q]
    (by intro i; fin_cases i <;> simp [hp, hq]) hmin hatt (R := 1) (by norm_num)
  rw [hm] at h
  rw [powerPrior_pi]
  norm_num [Fin.prod_univ_two, k, sq_abs, mul_pow, box] at h ⊢
  exact h

theorem powerPrior_integral (p q : ℝ) (F : W → ℝ) :
    (∫ w in box, F w ∂powerPrior p q) = ∫ w in box, powerWeight p q w * F w := by
  unfold powerPrior weightedPrior
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (s := box)
    (measurable_powerWeight p q).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ box_measurable]
  simp only [ENNReal.toReal_ofReal (powerWeight_nonneg _ _ _), smul_eq_mul]

theorem powerPrior_swap (p q : ℝ) {F G : W → ℝ}
    (hswap : ∀ v w : W, v 0 = w 1 → v 1 = w 0 → F v = G w) :
    (∫ w in box, F w ∂powerPrior p q) = ∫ w in box, G w ∂powerPrior q p := by
  rw [powerPrior_integral, powerPrior_integral]
  apply integral_swap
  intro v w h₀ h₁
  rw [hswap v w h₀ h₁, powerWeight, powerWeight, h₀, h₁, mul_comm (|w 1| ^ p)]

/-- This includes both the normalization (F = 1) and the likelihood of
any data record, even if the probes depend on earlier observations. -/
theorem powerPrior_same_evidence (p q : ℝ) (F : ℝ → ℝ) :
    (∫ w in box, F (w 0 * w 1) ∂powerPrior p q) =
      ∫ w in box, F (w 0 * w 1) ∂powerPrior q p := by
  apply powerPrior_swap
  intro v w h₀ h₁
  rw [h₀, h₁, mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

/-- The stochastic rate of any mixed absolute moment at the crossing. -/
theorem powerMoment_rate (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (hd : ∀ n i, |D n i| ≤ 1) :
    HasRateInProbability P
      (fun n ω => designCost (powerPrior p q) box (powerWeight r s) (fun w => w 0 * w 1)
        (D n) (fun i => Xs i ω))
      (fun n => (2 + strength (D n)) ^ (powerLambda p q - powerLambda (p+r) (q+s)) *
        Real.log (2 + strength (D n)) ^ (powerMult (p+r) (q+s) - powerMult p q)) := by
  refine designCost_rate (u := 0) (P := P) (D := D) (Y := fun _ i => Xs i)
    (μ := powerPrior p q) (S := box) (g := powerWeight r s) (f := fun w : W => w 0 * w 1)
    (l' := powerLambda (p+r) (q+s)) (m' := powerMult (p+r) (q+s)) (by norm_num)
    (power_exponents hp hq) ?_ box_measurable (measurable_powerWeight r s)
    (fun w _ => powerWeight_nonneg _ _ _) (by fun_prop) (fun _ hw => abs_prod_le hw)
    (powerPrior_finite hp hq) ?_ hd (fair_sample hiid D)
  · rw [weighted_powerPrior hp hq hr hs]
    exact power_exponents (add_nonneg hp hr) (add_nonneg hq hs)
  · rw [weighted_powerPrior hp hq hr hs]
    exact powerPrior_finite (add_nonneg hp hr) (add_nonneg hq hs)

/-- Mean squared reward under the power prior. -/
def powerCost (p q : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  designCost (powerPrior p q) box (fun w => w 0 ^ 2) (fun w => w 0 * w 1)
    (D n) (fun i => Xs i ω)

/-- The two ties p=q and p+2=q give distinct logarithmic corrections. -/
def powerScale (p q t : ℝ) :=
  if q < p then 1 else if p = q then (Real.log t)⁻¹ else
  if q < p + 2 then t ^ ((p-q)/2) else if p + 2 = q then Real.log t / t else t⁻¹

theorem powerScale_eq (p q t : ℝ) :
    powerScale p q t =
      t ^ (powerLambda p q - powerLambda (p+2) q) *
      Real.log t ^ (powerMult (p+2) q - powerMult p q) := by
  rcases lt_trichotomy p q with h | rfl | h
  · have h₁ : (p+1)/2 ≤ (q+1)/2 := by linarith
    rcases lt_trichotomy q (p+2) with h' | rfl | h'
    · have h₂ : (q+1)/2 ≤ (p+2+1)/2 := by linarith
      norm_num [powerScale, powerLambda, powerMult, h.not_gt, h.ne, h', h'.ne',
        min_eq_left h₁, min_eq_right h₂, show (p+1)/2 - (q+1)/2 = (p-q)/2 by ring]
    · norm_num [powerScale, powerLambda, powerMult, h.not_gt, h.ne, min_eq_left h₁,
        show (p+1)/2 - (p+2+1)/2 = -1 by ring, Real.rpow_neg_one]
      ring
    · have h₂ : (p+2+1)/2 ≤ (q+1)/2 := by linarith
      norm_num [powerScale, powerLambda, powerMult, h.not_gt, h.ne, h'.not_gt, h'.ne,
        min_eq_left h₁, min_eq_left h₂, show (p+1)/2 - (p+2+1)/2 = -1 by ring, Real.rpow_neg_one]
  · have h₂ : (p+1)/2 ≤ (p+2+1)/2 := by linarith
    norm_num [powerScale, powerLambda, powerMult, min_eq_right h₂, Real.rpow_neg_one]
  · have h₁ : (q+1)/2 ≤ (p+1)/2 := by linarith
    have h₂ : (q+1)/2 ≤ (p+2+1)/2 := by linarith
    norm_num [powerScale, powerLambda, powerMult, h, h.ne', show p+2 ≠ q by linarith,
      min_eq_right h₁, min_eq_right h₂]

theorem powerCost_rate (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (hd : ∀ n i, |D n i| ≤ 1) :
    HasRateInProbability P (powerCost p q D Xs) (fun n => powerScale p q (2 + strength (D n))) := by
  have h := powerMoment_rate hp hq (r := 2) (s := 0) (by norm_num) le_rfl hiid hd
  have hw : powerWeight 2 0 = fun w => w 0 ^ 2 := by
    funext w
    norm_num [powerWeight, sq_abs]
  simp only [hw, add_zero] at h
  simp only [powerScale_eq]
  exact h

private theorem powerScale_lower (p q : ℝ) {t : ℝ} (ht : 2 ≤ t) :
    Real.log 2 / t ≤ powerScale p q t := by
  have ht' : 0 < t := by linarith
  have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hinv : Real.log 2 / t ≤ t⁻¹ := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) ht'.le
  unfold powerScale
  split_ifs with h h' h'' h'''
  · exact (div_le_iff₀ ht').mpr (by linarith)
  · exact hinv.trans (inv_anti₀ (Real.log_pos (by linarith : 1 < t)) (Real.log_le_self ht'.le))
  · refine hinv.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) ht) ht'.le
  · exact hinv

theorem powerScale_tendsto_iff (p q : ℝ) (D : Design) :
    Tendsto (fun n => powerScale p q (2 + strength (D n))) atTop (𝓝 0) ↔
      p ≤ q ∧ Tendsto (fun n => strength (D n)) atTop atTop := by
  constructor
  · intro h
    constructor
    · by_contra! hq
      simp only [powerScale, ite_eq_left hq] at h
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
    · refine tendsto_atTop.mpr fun b => ?_
      have hp : 0 < Real.log 2 / (2 + |b|) := div_pos (Real.log_pos (by norm_num)) (by positivity)
      filter_upwards [h.eventually (gt_mem_nhds hp)] with n hn
      have hB := strength_nonneg (D n)
      by_contra! h'
      have hle := div_le_div_of_nonneg_left (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
        (by positivity : 0 < 2 + strength (D n))
        (by linarith [le_abs_self b] : 2 + strength (D n) ≤ 2 + |b|)
      exact hn.not_ge (hle.trans (powerScale_lower _ _ (by linarith)))
  · rintro ⟨hpq, h⟩
    have ht : Tendsto (fun n => 2 + strength (D n)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) h
    rcases hpq.eq_or_lt with rfl | hlt
    · simp only [powerScale, lt_self_iff_false, ↓reduceIte]
      exact (Real.tendsto_log_atTop.comp ht).inv_tendsto_atTop
    · simp only [powerScale, ite_eq_right hlt.not_gt, ite_eq_right hlt.ne]
      by_cases hq : q < p + 2
      · simp only [ite_eq_left hq, show (p-q)/2 = -((q-p)/2) by ring]
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < (q-p)/2)).comp ht
      · simp only [ite_eq_right hq]
        by_cases he : p + 2 = q
        · simp only [ite_eq_left he]
          exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
        · simp only [ite_eq_right he]
          exact ht.inv_tendsto_atTop

/-- The posterior learns a zero reward precisely when the design has
unbounded limiting strength and the prior does not favor the y=0 axis
more strongly than the x=0 axis. -/
theorem powerCost_consistent_iff (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (hd : ∀ n i, |D n i| ≤ 1) :
    TendstoInMeasure P (powerCost p q D Xs) atTop (fun _ => 0) ↔
      p ≤ q ∧ Tendsto (fun n => strength (D n)) atTop atTop := by
  rw [(powerCost_rate hp hq hiid hd).tendstoInMeasure_zero_iff, powerScale_tendsto_iff]
  refine Eventually.of_forall fun n => le_trans ?_
    (powerScale_lower p q (le_add_of_nonneg_right (strength_nonneg (D n))))
  exact div_nonneg (Real.log_pos (by norm_num)).le
    (add_nonneg (by norm_num) (strength_nonneg _))

end Rati.SLT.DiscountProbe
