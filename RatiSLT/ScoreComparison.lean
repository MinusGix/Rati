/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreWindow
import RatiSLT.ScoreShift

/-! # Comparing integrated risks through a score

Upper bounds can compare each coordinate separately. Lower
bounds only require a comparison on pairs reflected about
the candidate switch.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}

variable {p : ProbDist A ℝ} {r : ℝ → ℝ}

theorem integrated_band {g h q : ℝ → ℝ} (hg : IntervalIntegrable g volume a u)
    (hh : IntervalIntegrable h volume a u) (hq : IntervalIntegrable q volume a u)
    (hau : a ≤ u) (hm : 0 ≤ M) (hi : (∫ t in a..u, q t) ≤ 2 * d)
    (ht : ∀ t ∈ Icc a u, g t ≤ h t + 2 * M * q t + e) :
    (∫ t in a..u, g t) ≤ (∫ t in a..u, h t) + 4 * M * d + (u - a) * e := by
  have hj := hq.const_mul (2 * M)
  have he := intervalIntegral.integral_mono_on hau hg
    ((hh.add hj).add intervalIntegrable_const) ht
  rw [intervalIntegral.integral_add (hh.add hj) intervalIntegrable_const,
    intervalIntegral.integral_add hh hj, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at he
  linarith only [he, mul_le_mul_of_nonneg_left hi hm]

theorem UnitScore.upper (h : UnitScore p X K) (hr : Continuous r) (hm : 0 < M)
    (hb : |b| ≤ M) (hd : 0 ≤ d)
    (ht : ∀ t ∈ Icc (-M) M, r t ≤ scoreRisk p X b t + 2 * M * stepBand p X d t + e) :
    (∫ t in -M..M, r t) ≤ (1 + b ^ 2) / 2 + 4 * M * d + 2 * M * e := by
  have he := integrated_band (hr.intervalIntegrable _ _) (scoreRisk_integrable p X b _ _)
    (scoreShift_integrable p X d _ _) (by linarith : -M ≤ M) hm.le
    (stepBand_integral p X hd _ _) ht
  linarith only [he, (h.window hm hb).2]

theorem UnitScore.lower (h : UnitScore p X K) (hr : Continuous r) (hm : 0 < M)
    (hb : |b| ≤ M) (hd : 0 ≤ d)
    (ht : ∀ t ∈ Icc 0 M, scoreRisk p X b t + scoreRisk p X b (-t) ≤
      r t + r (-t) + 2 * M * (stepBand p X d t + stepBand p X d (-t)) + e) :
    (1 + b ^ 2) / 2 - 2 / M ^ 2 * K ≤ (∫ t in -M..M, r t) + 4 * M * d + M * e := by
  have hi := scoreRisk_integrable p X b
  have hj := scoreShift_integrable p X d
  have hk := hr.intervalIntegrable (μ := volume)
  have he := integrated_band ((hi 0 M).add (reflect_integrable hi M))
    ((hk 0 M).add (reflect_integrable hk M)) ((hj 0 M).add (reflect_integrable hj M))
    hm.le hm.le ((paired_integral hj M).le.trans (stepBand_integral p X hd _ _)) ht
  rw [paired_integral hi, paired_integral hk, sub_zero] at he
  exact (h.window hm hb).1.trans he

end Rati.SLT.Switch
