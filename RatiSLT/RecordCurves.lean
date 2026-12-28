/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PowerCDF
import RatiSLT.DirectRecords

/-! # Contributions of records at moving score and risk thresholds -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S : ℕ → ℝ} {p c x : ℝ}
open SingularLearningTheory

omit [IsProbabilityMeasure P] in
theorem momentReport_integrable {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n))
    (R : ℕ → ℝ) (p : ℝ) : Integrable (momentReport D Y R p n) P :=
  hx.joint_law.integrable_comp_of_integrable
    (g := fun a => Atom.directMoment (R n) p (likelihood (D n) a)) Integrable.of_finite

omit [MeasurableSpace Ω] in
theorem momentReport_nonneg {n : ℕ} (hr : 0 ≤ R n) (p : ℝ) (ω : Ω) :
    0 ≤ momentReport D Y R p n ω := by
  let F := likelihood (D n) (fun i => Y n i ω)
  have hd : 0 < direct F 1 := direct_pos (continuous_likelihood _ _) (likelihood_pos _ _)
  have hp (x) : 0 < F x := likelihood_pos _ _ _
  refine div_nonneg ?_ (add_nonneg (mul_nonneg hr (hp 0).le) hd.le)
  exact div_nonneg (integral_nonneg fun x =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg x) p) (hp x).le) zero_le_two

theorem momentReport_valid (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) :
    ∀ᶠ n in atTop, Integrable (momentReport D Y R p n) P ∧ 0 ≤ᵐ[P] momentReport D Y R p n ∧
      0 < ∫ ω, momentReport D Y R p n ω ∂P := by
  have hu := direct_moving hx hd ht h hp
  filter_upwards [(h.window ht).basic, hu.eventually
    (lt_mem_nhds (show 0 < 1 / (p + 1) by positivity))] with n hn he
  refine ⟨momentReport_integrable (hx n) R p, ae_of_all _ (momentReport_nonneg hn.2.2.2.le p), ?_⟩
  have hj := zero_lt_one.trans hn.2.1
  have hv : 0 < (2 / atomPrecision D R n) ^ ((p + 1) / 2) := by positivity
  exact pos_of_mul_pos_right ((zero_mul _).symm.trans_lt ((lt_div_iff₀ hv).mp he)) hn.2.2.2.le

theorem score_distribution (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) :
    PowerCDF atTop (fun n x => massShare P (momentReport D Y R p n) (eventScore D Y R n x))
      ((p + 1) / 2) :=
  PowerCDF.of_massShare (X := scorePosition D Y (atomSize D R)) (by positivity)
    (momentReport_valid hx hd ht h hp) fun _ hh =>
      score_shape hx hd ht h hp (Ioo_subset_Ioc_self hh)

theorem risk_distribution (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p) :
    PowerCDF atTop (fun n x => massShare P (momentReport D Y R p n) (eventRisk D Y R n x))
      ((p + 1) / 2) :=
  PowerCDF.of_massShare (X := riskPosition D Y (atomPrecision D R)) (by positivity)
    (momentReport_valid hx hd ht h hp) fun _ hh => risk_shape hx hd ht h hp (Ioo_subset_Ioc_self hh)

end Rati.SLT.DiscountProbe.Local
