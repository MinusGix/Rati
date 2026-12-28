/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectAccuracy
import RatiSLT.LogShiftModulus

/-! # Pricing by the reciprocal of the latent cost

On positive costs the increasing transformation y ↦ log t − 1/y
recovers the log moment to polynomial accuracy. It avoids truncating
the expansion of the reciprocal in powers of 1/log t.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
variable {J : ProbePlan} {C k m : ℕ} {T S : ℕ → ℝ}
variable {q : ℝ} {p : ℕ → Prop}
open ProductModel

def inverseLevel (t y : ℝ) := log t - 1 / y

def reciprocalPrice (t b : ℝ) := 1 / (log t - b)

theorem inverse_reciprocal (t b : ℝ) :
    inverseLevel t (reciprocalPrice t b) = b := by
  simp only [inverseLevel, reciprocalPrice, one_div, inv_inv, sub_sub_cancel]

theorem inverse_lt_inverse (t : ℝ) (hu : 0 < u) (hv : 0 < v) :
    inverseLevel t u < inverseLevel t v ↔ u < v := by
  rw [inverseLevel, inverseLevel, sub_lt_sub_iff_left, one_div, one_div, inv_lt_inv₀ hv hu]

def latentInverse (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  inverseLevel (H.timePath X i ω) (H.latentPath X i ω)

theorem latentPath_pos (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    0 < H.latentPath X i ω :=
  latentCost_pos (continuous_likelihood _ _) (likelihood_pos _ _)

theorem latent_lt_inverse (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) (hu : 0 < u) :
    H.latentPath X i ω < u ↔ H.latentInverse X ω i < inverseLevel (H.timePath X i ω) u :=
  (inverse_lt_inverse _ (H.latentPath_pos X ω i) hu).symm

theorem inverse_lt_latent (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) (hu : 0 < u) :
    u < H.latentPath X i ω ↔ inverseLevel (H.timePath X i ω) u < H.latentInverse X ω i :=
  (inverse_lt_inverse _ hu (H.latentPath_pos X ω i)).symm

namespace Typical
variable (h : H.Typical X ω)
include h

theorem inverse_accuracy (hq : q < 1) :
    Tendsto (fun i => H.timePath X i ω ^ q *
      (H.latentInverse X ω i - logShift (H.standardized X i ω))) atTop (𝓝 0) := by
  obtain ⟨p, hp, hp'⟩ := exists_between hq
  have he := (((isLittleO_log_rpow_atTop (sub_pos.mpr hp)).tendsto_div_nhds_zero.comp
    h.lil.grow).mul (h.approx.relative_error hp')).div h.approx.latent_limit one_ne_zero
  rw [mul_zero, zero_div] at he
  refine he.congr fun i => ?_
  have ht := zero_lt_two.trans_le (H.time_ge X i ω)
  have hl := Real.log_pos (one_lt_two.trans_le (H.time_ge X i ω))
  have hy := H.latentPath_pos X ω i
  change log (H.timePath X i ω) / H.timePath X i ω ^ (p - q) *
    (H.timePath X i ω ^ p * ((log (H.timePath X i ω) - logShift (H.standardized X i ω)) *
      H.latentPath X i ω - 1)) / (log (H.timePath X i ω) * H.latentPath X i ω) = _
  rw [latentInverse, inverseLevel, rpow_sub ht]
  field_simp
  ring

theorem price_accuracy (hq : q < 1) (ha : 0 < a) :
    ∀ᶠ i in atTop,
      |H.timePath X i ω ^ q * (H.directLevel X ω i - (1 + H.standardized X i ω ^ 2))| < a ∧
      |H.timePath X i ω ^ q * (H.latentInverse X ω i - logShift (H.standardized X i ω))| < a := by
  rw [← abs_zero] at ha
  exact ((h.approx.square_accuracy hq).abs.eventually (gt_mem_nhds ha)).and
    ((h.inverse_accuracy hq).abs.eventually (gt_mem_nhds ha))

end Typical
end Rati.SLT.DiscountProbe.ProbePlan
