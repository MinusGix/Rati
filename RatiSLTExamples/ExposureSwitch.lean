/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CenterPrice

/-! # Price multiples in units of total exposure

Whenever J/B tends to a finite limit v, multiples below
sqrt v cost the interior rate, and those strictly above
sqrt v cost an additional logarithm. At equality the finite
information, or a sufficiently tight estimate, matters.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}

theorem fisher_ratio (hs : Pooled S 1) (hr : 0 < r)
    (he : S.contaminationFisher ~[atTop] fun n => r * S.exposure n) :
    Tendsto (fun n => S.contaminationFisher n / S.exposure n) atTop (𝓝 r) := by
  have hb := hs.exposure.eventually (eventually_gt_atTop 0)
  have hh := (isEquivalent_iff_tendsto_one
    (hb.mono fun _ hn => (mul_pos hr hn).ne')).mp he
  have ht := hh.mul_const r
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hb] with n hn
  rw [Pi.div_apply]
  field_simp

def exposurePrice (S : Schedule) (b : ℝ) (n : ℕ) := b * windowScale (S.exposure n)

theorem exposure_window (S : Schedule) (hb : 0 < b) : InWindow S (exposurePrice S b) :=
  ⟨b, hb, b, hb, .of_forall fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem exposure_interior (hi : BoundedInfo S) (hs : Pooled S 1) (hp : 0 < p.val)
    (hp' : p.val < 1) (hb : 0 < b)
    (h : ∀ᶠ n in atTop, b ^ 2 * S.exposure n ≤ S.contaminationFisher n) :
    bestRisk S (equalMeanPrior p uniformWeight 0) (exposurePrice S b)
      =Θ[atTop] fun n => windowRate (S.exposure n) := by
  refine (exposure_window S hb).below hi hs hp hp' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1), h]
    with n hn he using critical_lower hn he

theorem exposure_below (hi : BoundedInfo S) (hs : Pooled S 1) (hp : 0 < p.val)
    (hp' : p.val < 1) (hb : 0 < b) (hr : 0 < r)
    (he : S.contaminationFisher ~[atTop] fun n => r * S.exposure n) (hu : b ^ 2 < r) :
    bestRisk S (equalMeanPrior p uniformWeight 0) (exposurePrice S b)
      =Θ[atTop] fun n => windowRate (S.exposure n) := by
  refine exposure_interior hi hs hp hp' hb ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0),
    (fisher_ratio hs hr he).eventually (le_mem_nhds hu)]
    with n hn ha using (le_div_iff₀ hn).mp ha

theorem exposure_above (hi : BoundedInfo S) (hs : Pooled S 1) (hp : 0 < p.val)
    (hp' : p.val < 1) (hb : 0 < b) (hr : 0 < r)
    (he : S.contaminationFisher ~[atTop] fun n => r * S.exposure n) (hu : r < b ^ 2) :
    bestRisk S (equalMeanPrior p uniformWeight 0) (exposurePrice S b)
      =Θ[atTop] fun n => √(log (S.exposure n)) / √(S.exposure n) := by
  obtain ⟨a, ha, ha'⟩ := exists_between hu
  have hh : √a / b < 1 := by
    rw [div_lt_one hb, sqrt_lt' hb]
    exact ha'
  refine (exposure_window S hb).above hi hs hp hp' hh ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1),
    (fisher_ratio hs hr he).eventually (ge_mem_nhds ha)] with n hn h'
  have hj := (div_le_iff₀ (zero_lt_one.trans hn)).mp h'
  rw [exposurePrice, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
  exact critical_upper hn hj

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
