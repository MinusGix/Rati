/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FrequencyTransfer
import RatiSLT.ScoreFrequency

/-! # The frequency floor forced by a small endpoint error

The estimate applies to any decision rule. The moment
term uses only mean zero and variance one for the score.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

theorem local_frequency (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool)
    (hg : 0 < G) (hm : 0 ≤ m) (hi : m + m ≤ G) :
    (∫ t in -m..m, accept (P (localFraction G (m + t))) f) ≤ G * frequency P f := by
  let g := fun t => accept (atFraction P t) f
  change (∫ t in -m..m, g ((m + t) / G)) ≤ _
  rw [intervalIntegral.integral_comp_add_left (fun t => g (t / G)),
    intervalIntegral.integral_comp_div g hg.ne', smul_eq_mul, add_neg_cancel, zero_div,
    frequency, integral_unit]
  exact mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval (f := g) (μ := volume)
      le_rfl (by positivity) ((div_le_one hg).mpr hi) (.of_forall fun _ => accept_nonneg _ _)
      ((accept_at hc f).intervalIntegrable _ _)) hg.le

theorem ScoreWindow.action_floor (h : ScoreWindow P Z K G m m) (hd : d ∈ Ioc 0 m)
    (f : A → Bool) :
    -actionShift P f G m ≤ d + m⁻¹ + 8 * windowError K G m m / d +
      2 * m * exp (frequencyCeiling m d) * miss (P 0) f := by
  let X := normScore Z G
  let q := fun t => scoreCDF (P 0) X (t + d)
  let g := fun t => accept (P (localFraction G (m + t))) f
  let e := exp (frequencyCeiling m d) * miss (P 0) f + windowError K G m m * (4 / (m * d))
  have hn := h.radius
  have hg : Continuous g := (accept_at h.continuous f).comp (by fun_prop)
  have hq : Monotone q := fun _ _ h => scoreCDF_mono _ _ (by linarith)
  have he (t : ℝ) (ht : t ∈ Icc (-m) m) : 1 ≤ g t + (q t + e) := by
    rw [← accept_add_miss (P (localFraction G (m + t))) f]
    exact add_le_add_right (h.frequency_transfer (abs_le.mpr ht) hd f) _
  have hi := intervalIntegral.integral_mono_on (μ := volume) (by linarith : -m ≤ m)
    intervalIntegrable_const ((hg.intervalIntegrable _ _).add
      (hq.intervalIntegrable.add intervalIntegrable_const)) he
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
    intervalIntegral.integral_add (hg.intervalIntegrable _ _)
      (hq.intervalIntegrable.add intervalIntegrable_const),
    intervalIntegral.integral_add hq.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hi
  have hj : (∫ t in -m..m, q t) ≤ m + d + m⁻¹ :=
    (h.score.normalized h.budget h.info).frequency hn hd.1.le
  have hk : (∫ t in -m..m, g t) ≤ G * frequency P f :=
    local_frequency h.continuous f h.scale hn.le h.end_le
  have ht : (m - -m) * e = 8 * windowError K G m m / d +
      2 * m * exp (frequencyCeiling m d) * miss (P 0) f := by
    have := hd.1
    unfold e
    field_simp
    ring
  rw [ht] at hi
  unfold actionShift
  linarith only [hi, hj, hk]

end Rati.SLT.Switch
