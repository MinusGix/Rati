/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalReversal
import RatiSLT.NormalBand

/-! # Geometry of the two limiting costs

At the price equal to the full cost at score zero, the reversal set
is a centered interval of absolute scores. Moving the price higher
shifts this interval outwards and can only reduce its width.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {r k s x y b : ℝ} {p : ℝ → ℝ}

theorem critical_eq (r k x : ℝ) :
    critical r k x = mass 0 / (2 * r) * Real.exp (x ^ 2 / 2) * (1 + x ^ 2 + k / 2) := by
  simp only [critical, mass, zero_pow (by decide : 2 ≠ 0), zero_div, Real.exp_zero, mul_one]
  ring

theorem critical_top (hr : 0 < r) (hk : 0 ≤ k) : Tendsto (critical r k) atTop atTop := by
  have hc := div_pos (mass_pos 0) (mul_pos zero_lt_two hr)
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_mul_atTop hc
  refine tendsto_atTop_mono (fun z => ?_) ht
  rw [critical_eq]
  exact mul_le_mul (le_mul_of_one_le_right hc.le
    (Real.one_le_exp_iff.mpr (by positivity))) (by linarith) (sq_nonneg _) (by positivity)

theorem critical_root (hr : 0 < r) (hk : 0 ≤ k) (hs : critical r k 0 < s) :
    ∃ x > 0, critical r k x = s := by
  have hc : Continuous (critical r k) := continuous_critical _ continuous_const
  obtain ⟨x, hx, he⟩ := intermediate_value_Ici hc.continuousOn (critical_top hr hk)
    (show s ∈ Ici (critical r k 0) from hs.le)
  exact ⟨x, lt_of_le_of_ne hx fun e => hs.ne ((congrArg _ e).trans he), he⟩

theorem critical_floor (hr : 0 < r) (hk : 0 ≤ k) (x : ℝ) :
    critical r k 0 ≤ critical r k x := by
  rw [← not_lt, critical_lt_iff hr hk, abs_zero]
  exact (abs_nonneg _).not_gt

/-- The absolute score of the outer boundary for price B(d) is at
most d + b, where b is the outer boundary at price B(0). -/
theorem critical_shift (hr : 0 < r) (hb : 0 ≤ b)
    (he : critical r 0 b = critical r k 0) (hx : 0 ≤ x) :
    critical r k x ≤ critical r 0 (x + b) := by
  let C := mass 0 / (2 * r)
  have hc : 0 < C := div_pos (mass_pos _) (by positivity)
  have hl : critical r k x = Real.exp (x ^ 2 / 2) * (critical r k 0 + C * x ^ 2) := by
    rw [critical_eq r k x]
    unfold C critical
    ring
  have hu : Real.exp (x ^ 2 / 2) * Real.exp (b ^ 2 / 2) ≤ Real.exp ((x+b) ^ 2 / 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_nonneg hx hb]
  have h : 1 ≤ Real.exp (b ^ 2 / 2) := Real.one_le_exp_iff.mpr (by positivity)
  rw [hl, ← he, critical_eq, critical_eq]
  change Real.exp _ * (C * _ * _ + C * x ^ 2) ≤ C * _ * _
  calc
    _ ≤ Real.exp (x ^ 2 / 2) *
        (C * Real.exp (b ^ 2 / 2) * (1 + b ^ 2 + 0 / 2) +
          C * Real.exp (b ^ 2 / 2) * x ^ 2) := by gcongr; exact le_mul_of_one_le_right hc.le h
    _ = C * (Real.exp (x ^ 2 / 2) * Real.exp (b ^ 2 / 2)) * (1 + x ^ 2 + b ^ 2) := by ring
    _ ≤ _ := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hu hc.le) ?_ (by positivity) (by positivity)
      nlinarith only [mul_nonneg hx hb]

theorem reversal_band (hr : 0 < r) (hk : 0 ≤ k) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : critical r k x = s) (hf : critical r 0 y = s) :
    reversal r k s = NormalBand.mass x y := by
  have hl (z : ℝ) : critical r 0 z < s ↔ |z| < y := by
    rw [← hf, critical_lt_iff hr le_rfl, abs_of_nonneg hy]
  have hu (z : ℝ) : s < critical r k z ↔ x < |z| := by
    rw [← he, critical_lt_iff hr hk, abs_of_nonneg hx]
  unfold reversal NormalBand.mass
  simp_rw [hl, hu, and_comm (a := |(_ : ℝ)| < y)]

theorem reversal_pos_iff (hr : 0 < r) (hk : 0 ≤ k) :
    0 < reversal r k s ↔ 0 < k ∧ critical r 0 0 < s := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero ((ENNReal.toReal_pos_iff.mp h).1.ne' :
      gaussianReal 0 1 {z | critical r 0 z < s ∧ s < critical r k z} ≠ 0)
    refine ⟨lt_of_le_of_ne hk fun he => ?_, (critical_floor hr le_rfl z).trans_lt hz.1⟩
    subst k
    exact hz.1.not_ge hz.2.le
  rintro ⟨hk', hs⟩
  obtain ⟨y, hy, hf⟩ := critical_root hr le_rfl hs
  rcases lt_or_ge s (critical r k 0) with hl | hl
  · refine lt_of_lt_of_le (NormalBand.pos le_rfl hy) (measureReal_mono ?_)
    intro z hz
    exact ⟨((critical_lt_iff hr le_rfl).mpr (hz.2.trans_le (le_abs_self _))).trans_eq hf,
      hl.trans_le (critical_floor hr hk z)⟩
  obtain ⟨x, hx, he⟩ := intermediate_value_Ici (continuous_critical r
    (continuous_const (y := k))).continuousOn (critical_top hr hk) (a := 0) hl
  rw [reversal_band hr hk hx hy.le he hf]
  have hxy : critical r 0 x < critical r 0 y :=
    ((critical_gap hr hk' x).trans_eq he).trans_eq hf.symm
  have hu := (critical_lt_iff hr le_rfl).mp hxy
  rw [abs_of_nonneg hx, abs_of_pos hy] at hu
  exact NormalBand.pos hx hu

end Rati.SLT.DiscountProbe.Local
