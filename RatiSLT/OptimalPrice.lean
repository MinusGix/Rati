/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalPrice

/-! # Which fixed price maximizes disagreement?

The unique maximizer is the lowest scaled cost attainable by the
full model in the Gaussian limit. The maximum is strictly below one
for every finite critical weight, and one can realize any target in
the open unit interval by calibrating this weight.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {r k s x y b : ℝ} {p : ℝ → ℝ}

theorem best_value (hr : 0 < r) (hk : 0 ≤ k) (hb : 0 ≤ b)
    (he : critical r 0 b = critical r k 0) :
    reversal r k (critical r k 0) = NormalBand.mass 0 b :=
  reversal_band hr hk le_rfl hb rfl he

private theorem below (hr : 0 < r) (hk : 0 < k) (hb : 0 < b)
    (he : critical r 0 b = critical r k 0) (hs : s < critical r k 0) :
    reversal r k s < NormalBand.mass 0 b := by
  by_cases hp : 0 < reversal r k s
  · obtain ⟨x, hx, hf⟩ := critical_root hr le_rfl ((reversal_pos_iff hr hk.le).mp hp).2
    have hxb := (critical_lt_iff hr le_rfl).mp ((hf.trans_lt hs).trans_eq he.symm)
    rw [abs_of_pos hx, abs_of_pos hb] at hxb
    refine lt_of_le_of_lt ?_ (NormalBand.strict hx.le hxb)
    rw [NormalBand.centered]
    refine measureReal_mono fun z hz => ?_
    exact ((critical_lt_iff hr le_rfl).mp (hz.1.trans_eq hf.symm)).trans_eq (abs_of_pos hx)
  exact (le_of_not_gt hp).trans_lt (NormalBand.pos le_rfl hb)

private theorem above (hr : 0 < r) (hk : 0 < k) (hb : 0 < b)
    (he : critical r 0 b = critical r k 0) (hs : critical r k 0 < s) :
    reversal r k s < NormalBand.mass 0 b := by
  obtain ⟨d, hd, hf⟩ := critical_root hr hk.le hs
  refine lt_of_le_of_lt (measureReal_mono ?_) (NormalBand.shift_lt hd hb)
  intro z hz
  have hl := (critical_lt_iff hr hk.le).mp (hf.trans_lt hz.2)
  have hu := (critical_lt_iff hr le_rfl).mp
    ((hz.1.trans_eq hf.symm).trans_le (critical_shift hr hb.le he hd.le))
  exact ⟨(abs_of_pos hd).symm.trans_lt hl, hu.trans_eq (abs_of_pos (by positivity))⟩

theorem best_price (hr : 0 < r) (hk : 0 < k) (hs : s ≠ critical r k 0) :
    reversal r k s < reversal r k (critical r k 0) := by
  obtain ⟨b, hb, he⟩ := critical_root hr le_rfl (critical_gap hr hk 0)
  rw [best_value hr hk.le hb.le he]
  exact hs.lt_or_gt.elim (below hr hk hb he) (above hr hk hb he)

theorem best_mem (hr : 0 < r) (hk : 0 < k) :
    reversal r k (critical r k 0) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨b, hb, he⟩ := critical_root hr le_rfl (critical_gap hr hk 0)
  rw [best_value hr hk.le hb.le he]
  exact ⟨NormalBand.pos le_rfl hb, NormalBand.lt_one hb.le⟩

/-- Critical weight whose optimal price yields absolute score radius b. -/
def calibrate (b : ℝ) := 2 * (Real.exp (b ^ 2 / 2) * (1 + b ^ 2) - 1)

theorem calibrated (hr : 0 < r) (hb : 0 < b) :
    0 < calibrate b ∧ reversal r (calibrate b) (critical r (calibrate b) 0) =
      NormalBand.mass 0 b := by
  have hk : 0 < calibrate b := by
    have hh : 1 ≤ Real.exp (b ^ 2 / 2) := Real.one_le_exp_iff.mpr (by positivity)
    have hx : 1 < 1 + b ^ 2 := lt_add_of_pos_right _ (by positivity)
    exact mul_pos zero_lt_two (sub_pos.mpr
      (hx.trans_le (le_mul_of_one_le_left (by positivity) hh)))
  refine ⟨hk, best_value hr hk.le hb.le ?_⟩
  rw [critical_eq]
  unfold critical calibrate
  ring

theorem calibrate_target (hr : 0 < r) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ k > 0, reversal r k (critical r k 0) = x := by
  obtain ⟨b, hb, he⟩ := NormalBand.realize hx.1 hx.2
  exact ⟨_, (calibrated hr hb).1, (calibrated hr hb).2.trans he⟩

end Rati.SLT.DiscountProbe.Local
