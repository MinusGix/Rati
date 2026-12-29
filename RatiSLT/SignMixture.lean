/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardSigns

/-! # The posterior near the largest attainable magnitude

Under radial selection, every continuous payoff is asymptotically
a mixture of its endpoint values. The same mixture probability works
for every payoff. It is the posterior mean of the sign rule, computed
using the original prior.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {g F : ℝ → ℝ} {x r a b : ℝ}

namespace SignRule
variable {D : ℝ → ℝ} {L : ℕ → ℝ → ℝ} {c d p : ℝ}
variable (P : SignRule) [IsFiniteMeasure μ]

theorem mix_error (hp : p ∈ Icc (0 : ℝ) 1) (a b c d : ℝ) :
    |mix p a b - mix p c d| ≤ |a - c| + |b - d| := by
  rw [show mix p a b - mix p c d = p * (a - c) + (1 - p) * (b - d) by unfold mix; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (sub_nonneg.mpr hp.2)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hp.2)
    (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hp.1))

theorem integrable_mix (hD : Continuous D) {f : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : IntegrableOn (fun x => mix (P.chance x) (f x) (g x) * D x)
      unitInterval μ := by
  simp only [mix, add_mul, mul_assoc]
  exact (P.integrable_mul (hf.mul hD).integrableOn_Icc).add
    (P.complement.integrable_mul (hg.mul hD).integrableOn_Icc)

omit [IsFiniteMeasure μ] in
theorem mix_mean (hi : IntegrableOn D unitInterval μ)
    (hd : 0 < ∫ x in unitInterval, D x ∂μ) (a b : ℝ) :
    posteriorMean μ unitInterval (fun x => mix (P.chance x) a b) D =
      mix (posteriorMean μ unitInterval P.chance D) a b := by
  have hh := P.integrable_mul hi
  have he (x) : mix (P.chance x) a b * D x =
      P.chance x * D x * (a - b) + D x * b := by unfold mix; ring
  simp only [posteriorMean, he, integral_add (hh.mul_const (a - b)) (hi.mul_const b),
    integral_mul_const]
  unfold mix
  field_simp
  ring

def deviation (g : ℝ → ℝ) (r x : ℝ) := |g |x| - g r| + |g (-|x|) - g (-r)|

theorem mean_error (hD : Continuous D) (hp : ∀ x, 0 < D x)
    (hd : 0 < ∫ x in unitInterval, D x ∂μ) (hg : Continuous g) (r : ℝ) :
    |posteriorMean μ unitInterval (P.average g) D -
      mix (posteriorMean μ unitInterval P.chance D) (g r) (g (-r))| ≤
      posteriorMean μ unitInterval (deviation g r) D := by
  have ha : IntegrableOn (fun x => P.average g x * D x) unitInterval μ :=
    P.integrable_mix hD (hg.comp continuous_abs) (hg.comp continuous_abs.neg)
  have hb := P.integrable_mix (μ := μ) hD (continuous_const (y := g r))
    (continuous_const (y := g (-r)))
  have hc : Continuous (fun x => deviation g r x * D x) := by unfold deviation; fun_prop
  rw [← P.mix_mean hD.integrableOn_Icc hd, posteriorMean, posteriorMean, posteriorMean,
    ← sub_div, abs_div, abs_of_pos hd]
  refine div_le_div_of_nonneg_right ((integral_error_abs ha hb).trans
    (integral_mono (ha.sub hb).abs hc.integrableOn_Icc ?_)) hd.le
  intro x
  dsimp only
  rw [← sub_mul, abs_mul, abs_of_pos (hp x)]
  exact mul_le_mul_of_nonneg_right (mix_error (P.unit x) _ _ _ _) (hp x).le

theorem mixture (h : RadialSelection L r) (hμ : μ unitInterval ≠ 0)
    (hr : priorRadius μ ≤ r) (hg : Continuous g) :
    Tendsto (fun n => posteriorMean (P.prior μ) unitInterval g (slice (L n)) -
      mix (posteriorMean μ unitInterval P.chance (slice (L n)))
        (g (priorRadius μ)) (g (-priorRadius μ))) atTop (𝓝 0) := by
  have hs := h.selects hμ hr
  have he : Tendsto (fun n => posteriorMean μ unitInterval (deviation g (priorRadius μ))
      (slice (L n))) atTop (𝓝 0) := by
    apply hs.payoff (by unfold deviation; fun_prop)
    intro x _ hx
    change |x| = priorRadius μ at hx
    simp [deviation, hx]
  refine squeeze_zero_norm (fun n => ?_) he
  rw [Real.norm_eq_abs, P.report μ (h.cont n) hg]
  exact P.mean_error (hs.cont n) (hs.pos n) (hs.evidence n) hg _

end SignRule
end Rati.SLT.ProductModel
