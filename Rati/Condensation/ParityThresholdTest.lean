/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPeakPrecision
import Rati.Condensation.ParityScreen

/-!
# A terminating rational comparison at any fixed precision

The old enclosure already gives 58 bits of width. Beyond that, use
the simultaneous iteration. An undecided answer comes with a bound
on the distance to the actual transition.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set Filter Topology Masks Priority Rati.Learning

open Rati.Condensation.Bracket

/-- Enclose the transition to width `2⁻ᵇ`. The height and mark
certificates are not evaluated here. -/
def threshold (b : ℕ) : Window :=
  if b ≤ 58 then fixed else
    let n := Refinement.rounds b
    let I := Refinement.around n (Refinement.iterate n).p
    ⟨I.lo,I.hi,(Refinement.enclose_spec b).1.1⟩

theorem threshold_width (b : ℕ) : (threshold b).hi - (threshold b).lo ≤ 1 / 2^b := by
  unfold threshold
  split
  · rename_i h
    exact (show fixed.hi - fixed.lo ≤ 1 / 2^58 by decide +kernel).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h))
  exact (Refinement.enclose_spec b).1.2

theorem threshold_close (b : ℕ) {x : ℝ}
    (h : x ∈ Icc ((threshold b).lo : ℝ) (threshold b).hi) :
    |x - star.p| ≤ unitError b := by
  have w := (Rat.cast_le (K := ℝ)).mpr (threshold_width b)
  push_cast at w
  have k := (threshold b).valid
  rw [abs_le, unitError]
  exact ⟨by linarith only [w,k.2,h.1],by linarith only [w,k.1,h.2]⟩

theorem unit_limit : Tendsto unitError atTop (𝓝 0) := by
  change Tendsto (fun b : ℕ => 1 / (2:ℝ)^b) atTop (𝓝 0)
  simpa only [div_pow,one_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem threshold_limits :
    Tendsto (fun b => ((threshold b).lo : ℝ)) atTop (𝓝 star.p) ∧
    Tendsto (fun b => ((threshold b).hi : ℝ)) atTop (𝓝 star.p) := by
  have between (b : ℕ) := (threshold b).valid.1.trans (threshold b).valid.2
  constructor <;> rw [Metric.tendsto_nhds] <;> intro ε he
  · filter_upwards [unit_limit.eventually_lt_const he] with b hb
    rw [Real.dist_eq]
    exact (threshold_close b (left_mem_Icc.mpr (between b))).trans_lt hb
  filter_upwards [unit_limit.eventually_lt_const he] with b hb
  rw [Real.dist_eq]
  exact (threshold_close b (right_mem_Icc.mpr (between b))).trans_lt hb

/-- A comparison for known noise. Only strict separation is reported. -/
def compareNoise (b : ℕ) (p : ℚ) : Verdict :=
  let W := threshold b
  if W.hi < p then .helps else if p < W.lo then .noGain else .undecided

variable {n : Noise} {p : ℚ}

theorem compareNoise_valid (hp : n.p = p) (b : ℕ) : (compareNoise b p).valid n := by
  have v := (threshold b).valid
  unfold compareNoise
  dsimp only
  split
  · rename_i h
    exact (helps_iff n).mpr (hp.symm ▸ v.2.trans_lt (Rat.cast_lt.mpr h))
  split
  · rename_i h
    exact mt (helps_iff n).mp (not_lt.mpr (hp ▸ (Rat.cast_lt.mpr h).le.trans v.1))
  trivial

theorem compareNoise_close {b : ℕ} (h : compareNoise b p = .undecided) :
    |(p : ℝ) - star.p| ≤ unitError b := by
  simp only [compareNoise] at h
  split at h
  · contradiction
  split at h
  · contradiction
  exact threshold_close b ⟨Rat.cast_le.mpr (le_of_not_gt ‹_›),Rat.cast_le.mpr (le_of_not_gt ‹_›)⟩

theorem compareNoise_waits :
    (∀ b, compareNoise b p = .undecided) ↔ (p : ℝ) = star.p := by
  constructor
  · intro h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto unit_limit
      (Eventually.of_forall fun b => compareNoise_close (h b))))
  intro h b
  have v := (threshold b).valid
  have lo : (threshold b).lo ≤ p := Rat.cast_le.mp (v.1.trans_eq h.symm)
  have hi : p ≤ (threshold b).hi := Rat.cast_le.mp (h.trans_le v.2)
  simp [compareNoise,not_lt.mpr lo,not_lt.mpr hi]

theorem compareNoise_eventually (h : (p : ℝ) ≠ star.p) :
    ∀ᶠ b in atTop, compareNoise b p ≠ .undecided := by
  filter_upwards [unit_limit.eventually_lt_const (abs_sub_pos.mpr h)] with b hb
  exact fun e => hb.not_ge (compareNoise_close e)

end Rati.Condensation.NoisyParity.Refined.Fit
