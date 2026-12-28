/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CharacteristicTaylor
import Mathlib.Probability.CentralLimitTheorem

/-! # Method of moments for convergence to the standard normal

The sample space and the probability measure may vary with the
index. Neither the observations nor their distributions have to
come from an independent experiment.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Complex Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
variable {u x : ℝ}
open ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

def polynomial (u : ℝ) (k : ℕ) (x : ℝ) :=
  ∑ j ∈ range k, coeff u j * (↑(x ^ j) : ℂ)

theorem polynomial_error (u x : ℝ) (hk : 0 < k) :
    ‖cexp (u * x * I) - polynomial u (2 * k) x‖ ≤
      errorCoeff u (2 * k) * x ^ (2 * k) := by
  have he := imaginary_remainder (u * x) _ (Nat.mul_pos (by decide : 0 < 2) hk)
  rw [ofReal_mul, abs_mul, mul_pow] at he
  have hh (j : ℕ) : coeff u j * (↑(x ^ j) : ℂ) = ((u : ℂ) * x * I) ^ j / j.factorial := by
    rw [coeff, ofReal_pow, mul_right_comm _ (x : ℂ), mul_pow ((u : ℂ) * I), div_mul_eq_mul_div]
  simp only [polynomial, hh]
  refine he.trans_eq ?_
  rw [errorCoeff, ← abs_pow x, abs_of_nonneg (Even.pow_nonneg (even_two_mul k) x)]
  ring

def polyMean (u : ℝ) (k : ℕ) (m : ℕ → ℝ) := ∑ j ∈ range k, coeff u j * (m j : ℂ)

theorem charFun_error (hx : Measurable X) (hi : ∀ j : ℕ, Integrable (fun ω => X ω ^ j) P)
    (u : ℝ) (hk : 0 < k) :
    ‖charFun (P.map X) u - polyMean u (2 * k) (fun j => ∫ ω, X ω ^ j ∂P)‖ ≤
      errorCoeff u (2 * k) * ∫ ω, X ω ^ (2 * k) ∂P := by
  have hc : Integrable (fun ω => cexp (u * X ω * I)) P := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω => ?_)
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have hh (j : ℕ) : Integrable (fun ω => coeff u j * (↑(X ω ^ j) : ℂ)) P :=
    ((hi j).ofReal).const_mul _
  have hp : Integrable (fun ω => polynomial u (2 * k) (X ω)) P :=
    integrable_finsetSum _ fun i _ => hh i
  have he : (∫ ω, polynomial u (2 * k) (X ω) ∂P) =
      polyMean u (2 * k) (fun j => ∫ ω, X ω ^ j ∂P) := by
    unfold polynomial polyMean
    rw [integral_finsetSum _ (fun j _ => hh j)]
    simp only [integral_const_mul, integral_complex_ofReal]
  rw [charFun_apply_real, integral_map hx.aemeasurable (by fun_prop), ← he,
    ← integral_sub hc hp, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono (hc.sub hp).norm
    ((hi _).const_mul _) fun ω => polynomial_error u (X ω) hk)

variable {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)] {Q : (n : ℕ) → Measure (A n)}
  [∀ n, IsProbabilityMeasure (Q n)] {Y : (n : ℕ) → A n → ℝ}

theorem charFun_of_moments (hy : ∀ n, Measurable (Y n))
    (hi : ∀ n, ∀ j : ℕ, Integrable (fun ω => Y n ω ^ j) (Q n))
    (hm : ∀ j : ℕ, Tendsto (fun n => ∫ ω, Y n ω ^ j ∂Q n) atTop (𝓝 (moment j))) (u : ℝ) :
    Tendsto (fun n => charFun ((Q n).map (Y n)) u) atTop (𝓝 (cexp (-(u : ℂ) ^ 2 / 2))) := by
  let G := cexp (-(u : ℂ) ^ 2 / 2)
  let M (n j : ℕ) := ∫ ω, Y n ω ^ j ∂Q n
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε / 3 := by positivity
  have hn := (partialChar_tendsto u).comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, ht, he⟩ := ((Metric.tendsto_nhds.mp hn _ hp).and
    ((error_tendsto u).eventually (gt_mem_nhds hp))).exists
  let j := 2 * (k + 1)
  have h₂ : Tendsto (fun n => polyMean u j (M n)) atTop (𝓝 (partialChar u (k + 1))) :=
    tendsto_finsetSum _ fun i _ => ((hm i).ofReal).const_mul _
  have h₃ := (hm j).const_mul (errorCoeff u j)
  have hu := h₃.eventually (gt_mem_nhds he)
  filter_upwards [Metric.tendsto_nhds.mp h₂ _ hp, hu] with n hn hn'
  have hc := (charFun_error (hy n) (hi n) u (Nat.succ_pos k)).trans_lt hn'
  change dist (partialChar u (k + 1)) G < ε / 3 at ht
  rw [dist_eq_norm] at ht hn ⊢
  have hv := (norm_sub_le_norm_sub_add_norm_sub (polyMean u j (M n))
    (partialChar u (k + 1)) G).trans_lt (add_lt_add hn ht)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (polyMean u j (M n)) G).trans_lt
    ((add_lt_add hc hv).trans_eq (by ring))

/-- The method of moments with a standard Gaussian target. -/
theorem normal_of_moments (hy : ∀ n, Measurable (Y n))
    (hi : ∀ n, ∀ j : ℕ, Integrable (fun ω => Y n ω ^ j) (Q n))
    (hm : ∀ j : ℕ, Tendsto (fun n => ∫ ω, Y n ω ^ j ∂Q n) atTop (𝓝 (moment j))) :
    TendstoInDistribution Y atTop id Q (gaussianReal 0 1) := by
  refine TendstoInDistribution.of_tendsto_charFun (fun n => (hy n).aemeasurable)
    aemeasurable_id fun u => ?_
  rw [Measure.map_id, charFun_gaussianReal]
  simpa [neg_div] using charFun_of_moments hy hi hm u

end Rati.Learning.Occupation
