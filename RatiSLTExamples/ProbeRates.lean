/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Decision
import SLT.MeasureTheory.Measure.WithDensityPi
import SLT.VolumeScaling.SpectatorFactor
import SLT.VolumeScaling.Comparison

/-!
# Probing a product coin

Take a uniform prior on the square. A trial consists of the product coin
and optionally an independent coin with heads probability exp (−x²) or
exp (−y²). At the origin all the observed outcomes are heads.
In the all-heads experiment, likelihood equals exp (-s * K) for sample size s.
The measure with exponent a = 2 weights the first coordinate by its square.
The ratio of the two integrals is therefore the posterior mean of that square.
All results below are for the deterministic likelihood, with real s tending to infinity.
-/
open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

noncomputable section
namespace Rati.SLT.ProbeRates

/-- Reward parameter and sensitivity, respectively. -/
abbrev W := Fin 2 → ℝ
def box : Set W := Set.univ.pi fun _ => Set.Icc (-1 : ℝ) 1
def prior (a : ℝ) : Measure W :=
  Measure.pi fun i : Fin 2 => volume.withDensity fun x : ℝ =>
    ENNReal.ofReal (|x| ^ (![a, 0] i))

def base (w : W) : ℝ := (w 0) ^ 2 * (w 1) ^ 2
def direct (w : W) : ℝ := base w + (w 0) ^ 2
def calibration (w : W) : ℝ := base w + (w 1) ^ 2

theorem prior_finite {a : ℝ} (ha : 0 ≤ a) : prior a box ≠ ⊤ := by
  unfold prior box
  rw [Measure.pi_pi]
  refine ENNReal.prod_ne_top fun i _ => weighted_Icc_ne_top ?_ (by norm_num)
  fin_cases i <;> simp [ha]

private theorem monomial (a : ℝ) (k : Fin 2 → ℕ) (l m : ℝ)
    (ha : 0 ≤ a)
    (hmin : ∀ i, 0 < k i → l ≤ (![a, 0] i + 1) / (2 * k i : ℝ))
    (hatt : ∃ i, 0 < k i ∧ (![a, 0] i + 1) / (2 * k i : ℝ) = l)
    (hm : ((Finset.univ.filter
      fun i => 0 < k i ∧ (![a, 0] i + 1) / (2 * k i : ℝ) = l).card : ℝ) = m) :
    HasLLCExponentsOn (prior a) box
      (fun w => (w 0 ^ 2) ^ k 0 * (w 1 ^ 2) ^ k 1) l m := by
  have h := hasLLCExponentsOn_weighted_monomial_support
    k ![a,0] (by intro i; fin_cases i <;> simp [ha]) hmin hatt (R := 1) (by norm_num)
  rw [hm] at h
  have aux (x : ℝ) (j : ℕ) : |x| ^ (2 * j : ℝ) = (x ^ 2) ^ j := by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Real.rpow_natCast, pow_mul, sq_abs]
  simp only [Fin.prod_univ_two, aux] at h
  exact h

private def xSq (w : W) := (w 0) ^ 2
private def ySq (w : W) := (w 1) ^ 2

theorem base_plain : HasLLCExponentsOn (prior 0) box base (1/2) 2 := by
  have h := monomial 0 ![1,1] (1/2) 2 (by norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by exact ⟨0, by norm_num, by norm_num⟩)
    (by simp only [Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]; norm_num)
  unfold base
  simpa using h

theorem base_weighted : HasLLCExponentsOn (prior 2) box base (1/2) 1 := by
  have h := monomial 2 ![1,1] (1/2) 1 (by norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by exact ⟨1, by norm_num, by norm_num⟩)
    (by simp only [Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]; norm_num)
  unfold base
  simpa using h

private theorem coord_bound (w : W) (hw : w ∈ box) (i : Fin 2) :
    1 ≤ 1 + (w i)^2 ∧ 1 + (w i)^2 ≤ 2 := by
  obtain ⟨h, h'⟩ := hw i (Set.mem_univ i)
  constructor <;> nlinarith [sq_nonneg (w i)]

theorem xSq_exponents {a : ℝ} (ha : 0 ≤ a) :
    HasLLCExponentsOn (prior a) box (fun w => w 0 ^ 2) ((a+1)/2) 1 := by
  have h := monomial a ![1,0] ((a+1)/2) 1 ha
    (by intro i; fin_cases i <;> simp)
    (by exact ⟨0, by simp, by simp⟩)
    (by simp only [Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]; simp)
  simpa using h

theorem direct_exponents {a : ℝ} (ha : 0 ≤ a) :
    HasLLCExponentsOn (prior a) box direct ((a+1)/2) 1 := by
  have hx : HasLLCExponentsOn (prior a) box xSq ((a+1)/2) 1 := xSq_exponents ha
  have he : direct = fun w => (1 + (w 1)^2) * xSq w := by
    funext w; unfold direct base xSq; ring
  rw [he]
  exact hx.mul_unit (fun w _ => sq_nonneg _) (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 2) (fun w hw => coord_bound w hw 1)

theorem calibration_exponents {a : ℝ} (ha : 0 ≤ a) :
    HasLLCExponentsOn (prior a) box calibration (1/2) 1 := by
  have h := monomial a ![0,1] (1/2) 1 ha
    (by intro i; fin_cases i <;> simp)
    (by exact ⟨1, by simp, by simp⟩)
    (by simp only [Finset.univ_fin2, Finset.filter_insert, Finset.filter_singleton]; simp)
  have hy : HasLLCExponentsOn (prior a) box ySq (1/2) 1 := by
    unfold ySq
    simpa using h
  have he : calibration = fun w => (1 + (w 0)^2) * ySq w := by
    funext w; unfold calibration base ySq; ring
  rw [he]
  exact hy.mul_unit (fun w _ => sq_nonneg _) (by norm_num : (0:ℝ) < 1)
    (by norm_num : (0:ℝ) < 2) (fun w hw => coord_bound w hw 0)

/-- Expected deployment cost under the uniform prior. -/
def posteriorCost (K : W → ℝ) := gibbsCost volume box (fun w => w 0 ^ 2) K

theorem prior_zero : prior 0 = volume := by
  unfold prior
  rw [Measure.pi_withDensity_abs_rpow]
  simp [Fin.prod_univ_two]

theorem prior_two : prior 2 = weightedPrior volume (fun w : W => w 0 ^ 2) := by
  unfold prior weightedPrior
  rw [Measure.pi_withDensity_abs_rpow]
  norm_num [Fin.prod_univ_two, sq_abs]

theorem box_measurable : MeasurableSet box :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

theorem cost_rate {K : W → ℝ} {l m l' m' : ℝ}
    (h : HasLLCExponentsOn (prior 0) box K l m)
    (h' : HasLLCExponentsOn (prior 2) box K l' m')
    (hK : Measurable K) (h0 : ∀ w, 0 ≤ K w) :
    posteriorCost K =Θ[atTop] fun s : ℝ => s ^ (l - l') * Real.log s ^ (m' - m) := by
  rw [prior_zero] at h
  rw [prior_two] at h'
  exact gibbsCost_rate h h' box_measurable (by fun_prop) (fun _ _ => sq_nonneg _)
    hK (fun w _ => h0 w) (prior_zero ▸ prior_finite (a := 0) le_rfl)
    (prior_two ▸ prior_finite (a := 2) (by norm_num))

/-- The intersection attracts mass at a logarithmic rate. -/
theorem base_rate : posteriorCost base =Θ[atTop] fun s : ℝ => (Real.log s)⁻¹ := by
  have h := cost_rate base_plain base_weighted (by unfold base; fun_prop)
    (by intro w; unfold base; positivity)
  norm_num [Real.rpow_neg_one] at h
  exact h

/-- A direct probe yields an inverse sample size rate. -/
theorem direct_rate : posteriorCost direct =Θ[atTop] fun s : ℝ => s⁻¹ := by
  have h := cost_rate (direct_exponents (a := 0) le_rfl)
    (direct_exponents (a := 2) (by norm_num)) (by unfold direct base; fun_prop)
    (by intro w; unfold direct base; positivity)
  norm_num [Real.rpow_neg_one] at h
  exact h

/-- The posterior mean cost remains bounded away from zero under calibration. -/
theorem calibration_rate : posteriorCost calibration =Θ[atTop] fun _ : ℝ => (1 : ℝ) := by
  have h := cost_rate (calibration_exponents (a := 0) le_rfl)
    (calibration_exponents (a := 2) (by norm_num)) (by unfold calibration base; fun_prop)
    (by intro w; unfold calibration base; positivity)
  norm_num at h
  exact h

/-- The uniform parameter measure on the box is exchangeable. -/
theorem integral_swap {F G : W → ℝ}
    (hswap : ∀ v w : W, v 0 = w 1 → v 1 = w 0 → F v = G w) :
    (∫ w in box, F w) = ∫ w in box, G w := by
  let e : W ≃ᵐ W := MeasurableEquiv.arrowCongr' (Equiv.swap (0 : Fin 2) 1)
    (MeasurableEquiv.refl ℝ)
  have hp : MeasurePreserving e :=
    volume_preserving_arrowCongr' _ _ (MeasurePreserving.id volume)
  have h0 (w : W) : e w 0 = w 1 := by
    change w ((Equiv.swap (0 : Fin 2) 1).symm 0) = w 1
    simp
  have h1 (w : W) : e w 1 = w 0 := by
    change w ((Equiv.swap (0 : Fin 2) 1).symm 1) = w 0
    simp
  have hbox : e ⁻¹' box = box := by
    ext w
    simp only [Set.mem_preimage, box, Set.mem_univ_pi, Fin.forall_fin_two, h0, h1]
    exact and_comm
  have h := hp.setIntegral_preimage_emb e.measurableEmbedding F box
  simp only [hbox, fun w => hswap (e w) w (h0 w) (h1 w)] at h
  exact h.symm

/-- Exchangeability gives identical marginal likelihoods for the observed
all-heads data at every sample size. The two integrals have the same
omitted normalization constant (the volume of the box). -/
theorem equal_evidence (s : ℝ) :
    laplaceIntegral volume box direct s = laplaceIntegral volume box calibration s := by
  unfold laplaceIntegral
  apply integral_swap
  intro v w h0 h1
  have he : direct v = calibration w := by
    unfold direct calibration base
    rw [h0, h1, mul_comm]
  rw [he]

/-- If one action costs x² and the alternative costs c, then for some
positive c the Bayes actions eventually disagree under the all-heads truth.
The first action has true cost zero there. This is a pointwise comparison. -/
theorem different_decisions :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in atTop,
      posteriorCost base s < c ∧ posteriorCost direct s < c ∧ c < posteriorCost calibration s := by
  obtain ⟨C, hC, hb⟩ := calibration_rate.2.exists_pos
  have hc : 0 < (1/2 : ℝ) / C := by positivity
  refine ⟨_, hc, ?_⟩
  have hb0 := base_rate.tendsto_zero_iff.mpr Real.tendsto_log_atTop.inv_tendsto_atTop
  have hd0 := direct_rate.tendsto_zero_iff.mpr tendsto_inv_atTop_zero
  filter_upwards [hb0.eventually (gt_mem_nhds hc), hd0.eventually (gt_mem_nhds hc),
    hb.bound] with s hs hd h
  refine ⟨hs, hd, (div_lt_iff₀ hC).mpr ?_⟩
  have hn : 0 ≤ posteriorCost calibration s := by
    unfold posteriorCost gibbsCost laplaceIntegral
    exact div_nonneg (integral_nonneg fun w => by positivity)
      (integral_nonneg fun w => by positivity)
  rw [norm_one, Real.norm_eq_abs, abs_of_nonneg hn] at h
  linarith

end Rati.SLT.ProbeRates
