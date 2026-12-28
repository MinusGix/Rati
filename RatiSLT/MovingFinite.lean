/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingPowers
import RatiSLT.FiniteEvents

/-! # Shrinking or growing prior atoms with finite-alphabet observations

The loss below is the posterior expectation under the product likelihood.
The reference model need not belong to a regular parametric family.
-/

noncomputable section
namespace Rati.SLT.Spike
open Rati.Learning SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype X] [MeasurableSingletonClass X] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {Q : ProbDist X ℝ}
  {w₀ : Fin d → ℝ} {M : (Fin d → ℝ) → ProbDist X ℝ}
  {S : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
  {l m u v q B : ℝ}
open scoped Topology
variable {c r : ℝ}
variable {R J U : ℕ → ℝ}

section

variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]

def atomPrior (μ : Measure W) (w₀ : W) (a : ℝ) := ENNReal.ofReal a • Measure.dirac w₀ + μ

theorem atom_posterior {w₀ : W} {S : Set W} {μ : Measure W} {g F : W → ℝ}
    (hS : MeasurableSet S) (hw : w₀ ∈ S) (hg : Measurable g)
    (hg₀ : ∀ w ∈ S, 0 ≤ g w) (hz : g w₀ = 0) (hu : F w₀ = 1)
    (hi : IntegrableOn F S μ) (hr : 0 ≤ r) :
    posteriorMean (atomPrior μ w₀ r) S g F = movingCost μ (weightedPrior μ g) S r F := by
  have he : weightedPrior (atomPrior μ w₀ r) g = weightedPrior μ g := by
    rw [weightedPrior, atomPrior, withDensity_add_measure, withDensity_smul_measure,
      dirac_withDensity' hg.ennreal_ofReal, hz, ENNReal.ofReal_zero, zero_smul,
      smul_zero, zero_add]
    rfl
  have hd : Integrable F (Measure.dirac w₀) := integrable_dirac (by finiteness)
  rw [posteriorMean_eq_ratio hS hg hg₀, he, atomPrior, Measure.restrict_add,
    Measure.restrict_smul,
    Measure.restrict_eq_self_of_ae_mem (μ := Measure.dirac w₀) (s := S) (by simpa using hw),
    integral_add_measure (hd.smul_measure ENNReal.ofReal_ne_top) hi, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal hr, smul_eq_mul, hu, mul_one]
  rfl

end

theorem sample_moving_ae (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) :
    ∀ᶠ n in atTop, ∀ g : (Fin d → ℝ) → ℝ, Measurable g → (∀ w ∈ S, 0 ≤ g w) → g w₀ = 0 →
      samplePosteriorCost (atomPrior μ w₀ (R n)) S g M Xs n =ᵐ[P]
        fun ω => movingCost μ (weightedPrior μ g) S (R n) (sampleRatio M w₀ Xs n ω) := by
  obtain ⟨_, _, _, _, _, _, _, _, hex⟩ := (iid_regular hiid h₀ hsupp hM hrfv he).basic
  have hx : ∀ᵐ ω ∂P, ∀ i, Q (Xs i ω) ≠ 0 :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae (ae_support Q)
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  filter_upwards [hex, eventually_gt_atTop (0 : ℕ), hr] with n hn hpos hr'
  obtain ⟨D, hD⟩ := hn
  intro g hg hg₀ hz
  filter_upwards [hx, (hD.total hS Set.Subset.rfl hμ).prod_right_ae] with ω hω hi
  rw [samplePosteriorCost_eq_gibbsCost hS h₀ hsupp hpos hω]
  exact atom_posterior hS hw hg hg₀ hz (by
    simp [empiricalExcessLoss, reference_zero]) hi hr'

theorem iid_moving_leading (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (hm : HasLLCExponentsOn μ S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (hv : HasLLCOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) (l + r) m c)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S)
    (hg : Measurable g) (hz : g w₀ = 0) (hB : 0 ≤ B)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧
      g w ≤ B * excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀ w ^ r)
    (hr : 0 ≤ r) (ha : Window l m (fun n => n) R U J) :
    Tendsto (fun n => R n * (∫ ω, samplePosteriorCost (atomPrior μ w₀ (R n))
      S g M Xs n ω ∂P) / laplaceScale (l + r) m (J n)) atTop (𝓝 c) := by
  have hK := measurable_excessLoss_finite Q w₀ hM
  obtain ⟨a, _, hn⟩ := rfv_loss_bounds hrfv
  have hν : weightedPrior μ g S ≠ ⊤ :=
    weightedPrior_finite (c := B * a ^ r) hS hμ fun w hw =>
      (hb w hw).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hn w hw).1 (hn w hw).2 hr) hB)
  have hh := ha.leading (iid_regular hiid h₀ hsupp hM hrfv he)
    (iid_tests_at ha.grows hiid h₀ hsupp hrfv fun w hw => (he w hw).le)
    hm hl hS hμ hK (fun w hw => (hn w hw).1) hg hν hB hb hr hv
  refine hh.congr' ?_
  filter_upwards [sample_moving_ae hiid h₀ hsupp hM hrfv he hS hμ hw
    (ha.basic.mono fun _ ht => ht.2.2.2.le)] with n hs
  rw [integral_congr_ae (hs g hg (fun w hw => (hb w hw).1) hz)]

theorem iid_moving_power (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (hm : HasLLCOn μ S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m c)
    (hc : 0 < c) (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S)
    (hr : 0 < r) (ha : Window l m (fun n => n) R U J) :
    let K := excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀
    Tendsto (fun n => R n * (∫ ω, samplePosteriorCost (atomPrior μ w₀ (R n)) S
      (fun w => K w ^ r) M Xs n ω ∂P) / laplaceScale (l + r) m (J n))
      atTop (𝓝 (c * (l / (l + r)))) := by
  intro K
  have hK : Measurable K := measurable_excessLoss_finite Q w₀ hM
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  have hz : K w₀ = 0 := by simp [K, excessLoss, reference_zero]
  have hv := weightedPrior_constant hm hl hS hμ hK (fun w hw => (hn w hw).1) hr.le
  exact iid_moving_leading hiid h₀ hsupp hM hrfv he (hm.hasLLCExponentsOn hc) hv hl hS hμ hw
    (hK.pow_const _) (by rw [hz, Real.zero_rpow hr.ne']) zero_le_one
    (fun w hw => ⟨Real.rpow_nonneg (hn w hw).1 _, (one_mul _).ge⟩) hr.le ha

/-- A compact realizable family. The only asymptotic assumptions on the odds
are U → ∞ and log U = o(n), with U the atom mass divided by the Laplace scale. -/
theorem compact_moving_power (hiid : IsIIDSample (M w₀).toPMF.toMeasure Xs P)
    (hsupp : ∀ w ∈ S, AbsCont (M w₀) (M w)) (hrev : ∀ w ∈ S, AbsCont (M w) (M w₀))
    (hM : ∀ x, Continuous fun w => M w x)
    (hm : HasLLCOn μ S (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) l m c)
    (hc : 0 < c) (hl : 0 < l) (hS : IsCompact S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S)
    (hr : 0 < r) (hu : Tendsto U atTop atTop)
    (he : ∀ᶠ n in atTop, U n = R n / laplaceScale l m n)
    (ho : Tendsto (fun n => Real.log (U n) / n) atTop (𝓝 0)) :
    let K := excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀
    Tendsto (fun n => R n * (∫ ω, samplePosteriorCost (atomPrior μ w₀ (R n)) S
      (fun w => K w ^ r) M Xs n ω ∂P) / laplaceScale (l + r) m (n / Real.log (U n)))
      atTop (𝓝 (c * (l / (l + r)))) := by
  have h := ratioFloor_compact hS (fun x => (hM x).continuousOn) hsupp w₀
  exact iid_moving_power hiid (AbsCont.refl _) hsupp (fun x => (hM x).measurable)
    (h.rfv (AbsCont.refl _) hsupp (centralCondition_realizable hsupp)) (ratio_one hrev)
    hm hc hl hS.measurableSet hμ hw hr
    (Window.of_ratio tendsto_natCast_atTop_atTop hu he ho)

end Rati.SLT.Spike
