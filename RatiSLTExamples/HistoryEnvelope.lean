/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EvidenceMean
import RatiSLTExamples.HistoryEvidence

/-!
# A joint exponential bound on signal and speed

The error variable combines B times the squared signal, amplified by
n^(b-α), and (b-α) log n. Its exponential moment stays bounded under
the joint law of the data and a posterior draw at a true zero signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence UnknownSpeed
open scoped ENNReal

variable {U : Type*} {f : U → ℝ} {z : U × ℝ} {b l m p q : ℝ} {n : ℕ}

def jointError (f : U → ℝ) (b l : ℝ) (n : ℕ) (z : U × ℝ) :=
  curvature ^ 2 / 576 * nestedLoss (fun w => f w ^ 2) (speedGap b)
    (endpointStrength b n) (Real.log n) z + l / 16 * (Real.log n * speedGap b z.2)

theorem jointError_nonneg (hn : 1 ≤ n) (hl : 0 < l) (f : U → ℝ) (b : ℝ) (z : U × ℝ) :
    0 ≤ jointError f b l n z := by
  have ht : 0 ≤ endpointStrength b n := strength_nonneg _
  have hL := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hg : 0 ≤ speedGap b z.2 := le_max_right _ _
  unfold jointError nestedLoss
  positivity

theorem gap_le_one (hb : b ≤ 1 / 2) {α : ℝ} (ha : 0 ≤ α) : speedGap b α ≤ 1 :=
  max_le (by linarith) zero_le_one

theorem jointError_upper (hn : 1 ≤ n) (hl : 0 < l) (hb : b ≤ 1 / 2)
    (hz : z.2 ∈ Icc 0 b) (hx : |f z.1| ≤ 1) :
    jointError f b l n z ≤
      curvature ^ 2 / 576 * (endpointStrength b n * Real.exp (Real.log n)) +
        l / 16 * Real.log n := by
  have ht : 0 ≤ endpointStrength b n := strength_nonneg _
  have hL := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hg := mul_le_of_le_one_right hL (gap_le_one hb hz.1)
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left hg (by positivity))
  exact (mul_le_of_le_one_right (by positivity) (by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) ht)

theorem tilted_majorant (hn : 1 ≤ n) (hs : 4 ≤ logSize n) (hl : 0 < l)
    (hb : b ≤ 1 / 2) (hz : z.2 ∈ Icc 0 b) (hx : |f z.1| ≤ 1) {y : ℝ}
    (hy : |y| ≤ Real.exp (jointError f b l n z)) :
    let x := Real.exp (-separation (curve f) (cumulative (decay b) n) (endpointStrength b n) z)
    let J := tiltedKernel (fun w => curvature ^ 2 / 144 * f w ^ 2) (speedGap b)
      l (endpointStrength b n) (Real.log n) z
    x ≤ J ∧ y ^ 4 * x ≤ J := by
  intro x J
  have h : Real.exp (jointError f b l n z) ^ 4 * x ≤ J := by
    dsimp only [x, J]
    rw [← Real.exp_nat_mul, ← Real.exp_add, tiltedKernel, Real.exp_le_exp, jointError]
    have he := separation_lower hn hs hb hz hx
    unfold nestedLoss at he ⊢
    push_cast
    linarith only [he]
  have hp : 0 ≤ x := (Real.exp_pos _).le
  have hu := Real.one_le_exp (jointError_nonneg hn hl f b z)
  refine ⟨(le_mul_of_one_le_left hp (one_le_pow₀ hu)).trans h, le_trans ?_ h⟩
  refine mul_le_mul_of_nonneg_right ?_ hp
  simpa only [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ y ^ 4)] using
    pow_le_pow_left₀ (abs_nonneg _) hy 4

variable [MeasurableSpace U] {μ : Measure U} {S : Set U} {ν : Measure ℝ} [IsFiniteMeasure ν]
  (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hl : 0 < l)
  (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f)
  (hν : HasLLCExponentsOn ν univ (speedGap b) p q) (hb : b ≤ 1 / 2)
  (hx : ∀ w ∈ S, |f w| ≤ 1) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include h hl hS hμ hf hν hb hx ha

theorem joint_envelope :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, ∀ g : U × ℝ → ℝ, Measurable g →
      (∀ᵐ z ∂joint μ S ν, |g z| ≤ Real.exp (jointError f b l n z)) →
      (reference n).expect (report (joint μ S ν) (curve f) g n) ≤ M := by
  have hk := curvature_pos
  have hc : 0 < curvature ^ 2 / 144 := by positivity
  have hw := h.mul_unit (u := fun _ => curvature ^ 2 / 144) (fun _ _ => sq_nonneg _) hc hc
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
  have hG : Measurable (speedGap b) := by unfold speedGap; fun_prop
  have hD : ∀ᵐ α ∂ν, speedGap b α ≤ 1 := ha.mono fun _ hα => gap_le_one hb hα.1
  have hK : Measurable (fun w => curvature ^ 2 / 144 * f w ^ 2) := by fun_prop
  obtain ⟨C, hC, ht⟩ := nested_tilt_upper hw hl hS hμ hK
    (fun _ _ => by positivity) hν hG (fun _ => le_max_right _ _) hD
  obtain ⟨a, hA, _, _, hu⟩ := evidence_bounds h hl hS hμ hf hν hb hx ha
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  have hv : Measurable (curve f) := sequence_measurable (hf.comp measurable_fst) measurable_snd
  refine ⟨(C/a + 1) * Real.sqrt 2 / 2, by positivity, ?_⟩
  filter_upwards [hu, (endpoint_atTop hb).eventually ht,
    log_n_atTop.eventually (eventually_ge_atTop 2), eventually_ge_atTop 1,
    logSize_atTop.eventually (eventually_ge_atTop 4)] with n hu' ht' hL hn hs
  intro g hg hg'
  have hi := integrable_tiltedKernel hS hμ hK (fun _ _ => by positivity)
    hG hD hl.le hu'.2.1.le (by linarith : 0 ≤ Real.log n)
  have hp := (mul_pos hA hu'.1).trans_le hu'.2.2.1
  have hh : ∀ᵐ z ∂(μ.restrict S).prod ν, |f z.1| ≤ 1 ∧ z.2 ∈ Icc 0 b :=
    (Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem hS).mono hx)).and
      (Measure.quasiMeasurePreserving_snd.ae ha)
  refine report_mean (μ := (μ.restrict S).prod ν) hv hu'.2.1 le_rfl hp hi
    ((ht' _ hL).trans ?_) hg (B := Real.exp (curvature ^ 2 / 576 *
      (endpointStrength b n * Real.exp (Real.log n)) + l / 16 * Real.log n)) ?_ ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu'.2.2.1
      (by positivity : 0 ≤ C / a))
    unfold evidenceScale
    field_simp
  · filter_upwards [hg', hh] with z hz hw
    exact hz.trans (Real.exp_le_exp.mpr (jointError_upper hn hl hb hw.2 hw.1))
  · filter_upwards [hg', hh] with z hz hw
    exact tilted_majorant hn hs hl hb hw.2 hw.1 hz

end Rati.SLT.DiscountProbe.Ages
