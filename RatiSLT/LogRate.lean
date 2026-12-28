/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical
import Rati.Learning.Measure

/-!
# Evidence scales with a bounded mean absolute log error

For a positive statistic and positive deterministic scale, work in
logarithms. The estimate passes through quotients on the same record.
It gives a two-sided order in probability and an expected log estimate.
No independence between the numerator and denominator is needed.
-/

noncomputable section
namespace Rati.SLT

open Rati.Learning Filter MeasureTheory
open scoped ENNReal

variable {I : ℕ → Type*} [∀ n, Fintype (I n)]

def HasLogRate (p : ∀ n, ProbDist (I n) ℝ) (Y : ∀ n, I n → ℝ) (r : ℕ → ℝ) : Prop :=
  ∃ M > (0 : ℝ), ∀ᶠ n in atTop, 0 < r n ∧ (∀ a, 0 < Y n a) ∧
    (p n).expect (fun a => |Real.log (Y n a) - Real.log (r n)|) ≤ M

namespace HasLogRate

variable {p : ∀ n, ProbDist (I n) ℝ} {Y Z : ∀ n, I n → ℝ} {r s : ℕ → ℝ}

theorem congr (h : HasLogRate p Y r) (hY : ∀ᶠ n in atTop, ∀ a, Y n a = Z n a)
    (hr : r =ᶠ[atTop] s) : HasLogRate p Z s := by
  obtain ⟨M, hM, ht⟩ := h
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht, hY, hr] with n hn he hs
  rwa [← funext he, ← hs]

theorem div (hy : HasLogRate p Y r) (hz : HasLogRate p Z s) :
    HasLogRate p (fun n a => Y n a / Z n a) (fun n => r n / s n) := by
  obtain ⟨A, hA, ha⟩ := hy
  obtain ⟨B, hB, hb⟩ := hz
  refine ⟨A+B, add_pos hA hB, ?_⟩
  filter_upwards [ha, hb] with n hn hm
  refine ⟨div_pos hn.1 hm.1, fun a => div_pos (hn.2.1 a) (hm.2.1 a), ?_⟩
  refine le_trans ((p n).expect_mono ?_) ((le_of_eq (ProbDist.expect_add _ _ _)).trans
    (add_le_add hn.2.2 hm.2.2))
  intro a
  rw [Real.log_div (hn.2.1 a).ne' (hm.2.1 a).ne', Real.log_div hn.1.ne' hm.1.ne',
    sub_sub_sub_comm]
  exact abs_sub _ _

theorem expected_log (h : HasLogRate p Y r) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
      |(p n).expect (fun a => Real.log (Y n a)) - Real.log (r n)| ≤ M := by
  obtain ⟨M, hM, ht⟩ := h
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht] with n hn
  have he (f : I n → ℝ) : |(p n).expect f| ≤ (p n).expect (fun a => |f a|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [abs_mul, abs_of_nonneg ((p n).nonneg a)]
  have hb := he (fun a => Real.log (Y n a) - Real.log (r n))
  rw [ProbDist.expect_sub, ProbDist.expect_const] at hb
  exact hb.trans hn.2.2

/-- A bounded mean log error gives a lower bound on the arithmetic mean.
An upper bound needs additional control of rare records. -/
theorem mean_lower (h : HasLogRate p Y r) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * r n ≤ (p n).expect (Y n) := by
  obtain ⟨M, _, ht⟩ := h
  refine ⟨Real.exp (-M), Real.exp_pos _, ?_⟩
  filter_upwards [ht] with n hn
  have hr := hn.1
  have hc := mul_pos (Real.exp_pos (-M)) hr
  have hu := (p n).expect_mono (f := fun a => Real.log (Y n a) - Real.log (r n) + M + 1)
    (g := fun a => (Real.exp (-M) * r n)⁻¹ * Y n a) (fun a => by
      have hy := hn.2.1 a
      have he := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.mpr hc) hy)
      rw [Real.log_mul (inv_pos.mpr hc).ne' hy.ne', Real.log_inv,
        Real.log_mul (Real.exp_pos _).ne' hr.ne'] at he
      rw [Real.log_exp] at he
      linarith)
  simp only [ProbDist.expect_add, ProbDist.expect_sub, ProbDist.expect_const,
    ProbDist.expect_const_mul] at hu
  have he := ((p n).expect_mono fun a => neg_le_abs
    (Real.log (Y n a) - Real.log (r n))).trans hn.2.2
  simp only [neg_sub, ProbDist.expect_sub, ProbDist.expect_const] at he
  have ht' : 1 ≤ (Real.exp (-M) * r n)⁻¹ * (p n).expect (Y n) := by linarith
  rwa [← div_eq_inv_mul, one_le_div hc] at ht'

open Asymptotics in
theorem mean_order (h : HasLogRate p Y r) {C : ℝ}
    (hu : ∀ᶠ n in atTop, (p n).expect (Y n) ≤ C * r n) :
    (fun n => (p n).expect (Y n)) =Θ[atTop] r := by
  obtain ⟨c, hc, hl⟩ := h.mean_lower
  obtain ⟨_, _, ht⟩ := h
  have he : ∀ᶠ n in atTop, 0 < r n ∧ 0 < (p n).expect (Y n) := by
    filter_upwards [hl, ht] with n hn hm using ⟨hm.1, (mul_pos hc hm.1).trans_le hn⟩
  constructor
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hu, he] with n hn hp
    simpa only [Real.norm_eq_abs, abs_of_pos hp.2, abs_of_pos hp.1] using hn
  refine isBigO_iff.mpr ⟨c⁻¹, ?_⟩
  filter_upwards [hl, he] with n hn hp
  rw [Real.norm_eq_abs, abs_of_pos hp.1, Real.norm_eq_abs, abs_of_pos hp.2, le_inv_mul_iff₀ hc]
  exact hn

private theorem bounds {y t K : ℝ} (hy : 0 < y) (ht : 0 < t)
    (h : |Real.log y - Real.log t| ≤ K) :
    Real.exp (-K) * t ≤ y ∧ y ≤ Real.exp K * t := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [← le_div_iff₀ ht, ← div_le_iff₀ ht,
    ← Real.exp_log (div_pos hy ht), Real.log_div hy.ne' ht.ne']
  exact ⟨Real.exp_le_exp.mpr hl, Real.exp_le_exp.mpr hu⟩

theorem rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]
    {X : ∀ n, Ω → I n} (h : HasLogRate p Y r)
    (hX : ∀ n, MeasurePreserving (X n) P (p n).toPMF.toMeasure) :
    HasRateInProbability P (fun n ω => Y n (X n ω)) r := by
  obtain ⟨M, hM, ht⟩ := h
  intro ε hε
  let K := M / ε
  have hp : 0 < K := div_pos hM hε
  refine ⟨Real.exp (-K), Real.exp_pos _, Real.exp K, Real.exp_pos _, ?_⟩
  filter_upwards [ht] with n hn
  let G (a : I n) := |Real.log (Y n a) - Real.log (r n)|
  have hi : Integrable (G ∘ X n) P :=
    (hX n).integrable_comp_of_integrable (g := G) Integrable.of_finite
  have he : (∫ ω, G (X n ω) ∂P) ≤ M := by
    rw [← integral_map (hX n).measurable.aemeasurable
      (measurable_of_finite G).aestronglyMeasurable, (hX n).map_eq, ProbDist.integral_toPMF]
    exact hn.2.2
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  refine (measureReal_mono (s₂ := {ω | K ≤ G (X n ω)}) ?_).trans ?_
  · exact fun ω hw => le_of_not_ge fun hx => hw (bounds (hn.2.1 _) hn.1 hx)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hi K
  apply (mul_le_mul_iff_right₀ hp).mp
  exact (hm.trans he).trans_eq (div_mul_cancel₀ _ hε.ne').symm

end HasLogRate
end Rati.SLT
