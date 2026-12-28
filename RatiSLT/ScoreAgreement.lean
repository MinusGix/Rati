/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionTransfer
import RatiSLT.UniversalPolicy

/-! # The sharpness of the score rule

For any finite limiting scaled cap, attaining the optimal limiting
mean effect at a single positive critical scale determines the
scaled null odds in mean absolute error. This uses the distribution
of the observations and does not constrain exceptional records.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection
variable {B S : ℕ → ℝ} {R : ℕ → Ω → ℝ} {a b : ℝ}

def scaledRule (D : Design) (R : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  root (D n) * R n ω

def AgreesWithScore (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (B : ℕ → ℝ) (a : ℝ) (R : ℕ → Ω → ℝ) :=
  Tendsto (fun n => ∫ ω, |root (D n) * R n ω -
    root (D n) * scoreRule D Y n a (B n) ω| ∂P) atTop (𝓝 0)

theorem normalRisk_diff (x : ℝ) :
    ∀ᵐ z ∂gaussianReal 0 1, normalRisk z ≠ x := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let y := Real.sqrt (x - 1)
  filter_upwards [Measure.ae_ne _ y, Measure.ae_ne _ (-y)] with z hz hz'
  intro he
  change 1 + z ^ 2 = x at he
  have hs : z ^ 2 = x - 1 := by linarith only [he]
  have hy : y ^ 2 = x - 1 := Real.sq_sqrt (hs ▸ sq_nonneg z)
  exact (not_or.mpr ⟨hz, hz'⟩) (sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hy.symm))

omit [IsProbabilityMeasure P] in
theorem scaled_admissible (D : Design) (hr : Allowed (B n) (R n))
    (hu : root (D n) * B n ≤ b) : Admissible (scaledRule D R n) b :=
  ⟨measurable_const.mul hr.1, fun ω => ⟨mul_nonneg (root_pos _).le (hr.2 ω).1,
    (mul_le_mul_of_nonneg_left (hr.2 ω).2 (root_pos _).le).trans hu⟩⟩

theorem selected_scaled (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (R : ℕ → Ω → ℝ) :
    selectedRisk P D Y n (R n) =
      weightedMean P (riskSample D Y n) (retention (evidenceSample D Y n) (scaledRule D R n)) := by
  rw [selectedRisk, show inclusion D Y n (R n) = _ from funext (inclusion_eq D Y n (R n))]
  rfl

theorem score_agreement (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) (ha : 0 ≤ a)
    (hw : Tendsto (fun n => root (D n) * B n) atTop (𝓝 a))
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n)) :
    Tendsto (fun n => selectedRisk P D Y n (R n)) atTop (𝓝 (adaptiveScale a)) ↔
      AgreesWithScore P D Y B a R := by
  let G := fun n => scoreRule D Y n a (B n)
  have hg : ∀ᶠ n in atTop, Allowed (B n) (G n) :=
    hb.mono fun n hn => score_allowed (hx n) _ hn
  have hh := hw.eventually (ge_mem_nhds (lt_add_one a))
  have hu : ∀ᶠ n in atTop, 0 ≤ root (D n) * B n :=
    hb.mono fun _ hi => mul_nonneg (root_pos _).le hi
  have hl := minimumRisk_along hx hd ht hu
    ((adaptiveScale_continuous a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hw, hu⟩))
  have hs : Tendsto (fun n => selectedRisk P D Y n (G n)) atTop (𝓝 (adaptiveScale a)) :=
    score_selected hx hd ht hb ha hw
  have hm := Eventually.of_forall (f := atTop) fun n => sampleModel (hx n)
  have hc : 0 < a + 1 := by positivity
  simp_rw [selected_scaled P D Y _ G] at hs
  simp_rw [selected_scaled P D Y _ R]
  constructor
  · intro h
    refine odds_agree (D := fun n => root (D n) * B n) (sampled_joint hx hd ht) ?_ hm hc
      (hu.and hh) (hr.mono fun n hn => scaled_admissible D hn le_rfl)
      (hg.mono fun n hn => scaled_admissible D hn le_rfl) hl h hs
    exact (normalRisk_diff _).mono fun z hz => ⟨normalEvidence_pos _, hz⟩
  intro h
  obtain ⟨C, _, hC⟩ := direct_powers 2
  refine odds_transfer (b := C) (sampled_joint hx hd ht) normalModel hm hc
    ((hr.and hh).mono fun n hn => scaled_admissible D hn.1 hn.2)
    ((hg.and hh).mono fun n hn => scaled_admissible D hn.1 hn.2)
    (Eventually.of_forall fun n => ?_) h hs
  let f := fun u => scaledRisk (D n) u ^ 2
  exact ⟨(hx n).joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite,
    ((hx n).integral_joint f).trans_le (hC _ (hd n))⟩


/-- Achieving the best limiting effect for one c already forces
agreement and hence optimality at every positive critical scale. -/
theorem optimal_iff_agreement (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) (ha : 0 ≤ a)
    (hw : Tendsto (fun n => root (D n) * B n) atTop (𝓝 a))
    (hr : ∀ᶠ n in atTop, Allowed (B n) (R n))
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c)) :
    Tendsto (fun n => policyMean P D Y n (R n) (S n)) atTop (𝓝 (adaptiveEffect c a)) ↔
      AgreesWithScore P D Y B a R :=
  (policyMean_limit_iff hx hd ht hs hc he hb hr (zero_lt_one.trans
    (adaptiveScale_mem ha).1)).trans (score_agreement hx hd ht hb ha hw hr)

end Rati.SLT.DiscountProbe.Local
