/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenDistance
import Rati.Learning.UnbiasedThreshold

/-!
# A later decision about which side of the crossing holds

The shared record is the only observation. A mistake costs the
distance to the crossing. The score is fixed before seeing any data.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Experiments

variable {Y : Type*} [Fintype Y] {N M : ℕ}

/-- Choose high or low. The payoff difference is the signed
distance to the critical noise level. -/
def utility (w : Noise) (a : Bool) : ℝ := if a then w.p - star.p else 0

theorem gap_eq (w : Noise) : payoffGap utility true false w = w.p - star.p := by
  simp [payoffGap, utility]

def loss (n : Noise) (P : ProbDist Y ℝ) (d : Y → ProbDist Bool ℝ) :=
  P.expect fun w => (d w).expect (actionRegret utility n)

def score (b : Bool) : ℝ := (if b then -1 else 1) - star.p

def choose (w : Fin N → Bool) :=
  ProbDist.dirac (R := ℝ) (thresholdAction (ProbDist.sampleAverage score w))

def noiseScale (N : ℕ) := 1 / √(N : ℝ)

theorem scale_positive (hn : 0 < N) : 0 < noiseScale N := by
  unfold noiseScale
  positivity

theorem scale_squared (hn : 0 < N) : (N : ℝ) * noiseScale N ^ 2 = 1 := by
  rw [noiseScale, div_pow, Real.sq_sqrt (by positivity)]
  field_simp

namespace Device

variable (D : Device) (n : Noise)

theorem gate_mean : (D.gateLaw n).expect score = payoffGap utility true false n := by
  rw [ProbDist.expect, Fintype.sum_bool, D.gate_yes, D.gate_no, gap_eq]
  norm_num [score]
  ring

theorem gate_variance :
    (D.gateLaw n).expect (fun w => score w ^ 2) - ((D.gateLaw n).expect score) ^ 2 =
      1 - n.p ^ 2 := by
  rw [D.gate_mean, gap_eq, ProbDist.expect, Fintype.sum_bool, D.gate_yes, D.gate_no]
  norm_num [score]
  ring

/-- One deterministic rule works uniformly over all noise levels. -/
theorem gate_risk (hn : 0 < N) :
    loss n ((D.gateLaw n).iid N) choose ≤ noiseScale N / 2 := by
  simp only [loss, choose, ProbDist.expect_dirac]
  refine unbiased_regret _ _ (scale_positive hn) ?_ ?_
  · rw [ProbDist.expect_sampleAverage _ _ hn, D.gate_mean]
  rw [ProbDist.expect_sampleAverage _ _ hn, ProbDist.variance_sampleAverage _ _ hn,
    D.gate_variance, noiseScale, div_pow, Real.sq_sqrt (by positivity), one_pow]
  exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)

end Device

variable {m n : Noise} {a : ℝ}

/-- The same prior works against every rule, including randomized ones. -/
theorem paired_risk (P Q : ProbDist Y ℝ) (d : Y → ProbDist Bool ℝ)
    (hm : m.p = star.p + a) (hn : n.p = star.p - a) (ha : 0 < a)
    (hc : P.triangular Q ≤ 1 / 2) :
    a / 4 ≤ (loss m P d + loss n Q d) / 2 := by
  have nn (v : Noise) (w : Y) : 0 ≤ (d w).expect (actionRegret utility v) :=
    ((d w).expect_const 0).symm.le.trans ((d w).expect_mono (actionRegret_nonneg utility v))
  have hw (w : Y) :
      a ≤ (d w).expect (actionRegret utility m) + (d w).expect (actionRegret utility n) := by
    rw [← ProbDist.expect_add]
    refine ((d w).expect_const a).symm.le.trans ((d w).expect_mono fun j => ?_)
    cases j
    · refine le_add_of_le_of_nonneg ?_ (actionRegret_nonneg _ _ _)
      rw [binary_regret_eq, gap_eq, hm]
      simp
    refine le_add_of_nonneg_of_le (actionRegret_nonneg _ _ _) ?_
    rw [binary_regret_eq, gap_eq, hn]
    simp
  unfold loss
  linarith only [two_point_loss P Q (nn m) (nn n) hw,
    mul_le_mul_of_nonneg_left (ProbDist.half_overlap_of_triangular hc) ha.le]

namespace Device

variable (D : Device)

theorem flag_close (hc : center m n = star.p)
    (hb : (M : ℝ) * radius m n ^ 2 ≤ 702 / 4) :
    ((D.flagLaw m).iid M).triangular ((D.flagLaw n).iid M) ≤ 1 / 2 := by
  refine (ProbDist.triangular_iid _ _ M).trans ?_
  rw [D.flag_distance, ← mul_div_assoc, div_le_iff₀ (scale_pos _ _), hc]
  linarith only [scale_center.1, mul_le_mul_of_nonneg_right hb
    (show 0 ≤ slope by linarith only [slope_box.1])]

end Device

theorem symmetric_pair (ha : 0 < a) (hl : a < star.p) :
    ∃ m n : Noise, m.p = star.p + a ∧ n.p = star.p - a :=
  ⟨⟨_, by linarith only [ha, hl], by linarith only [hl, Trial.peak_short.2.2]⟩,
   ⟨_, sub_pos.mpr hl, by linarith only [ha, Trial.peak_short.2.2]⟩, rfl, rfl⟩

namespace Device

variable (D : Device)

/-- One prior for each admissible radius. Only the flag sample
size enters the constraint. -/
theorem flag_risk (ha : 0 < a) (hl : a < star.p) (hb : (M : ℝ) * a ^ 2 ≤ 702 / 4) :
    ∃ m n : Noise, m.p = star.p + a ∧ n.p = star.p - a ∧
      ∀ d : (Fin M → Bool × Bool) → ProbDist Bool ℝ,
        a / 4 ≤ (loss m ((D.flagLaw m).iid M) d + loss n ((D.flagLaw n).iid M) d) / 2 := by
  obtain ⟨m, n, hm, hn⟩ := symmetric_pair ha hl
  refine ⟨m, n, hm, hn, fun d => paired_risk _ _ d hm hn ha (D.flag_close ?_ ?_)⟩
  · unfold center
    rw [hm, hn]
    ring
  rwa [show radius m n = a by unfold radius; rw [hm, hn]; ring]

/-- Even 43 times as many ordered records give strictly higher
worst-case regret. The gate risk on every possible noise is smaller
than the average risk for the flags on this explicit pair. -/
theorem beats (hN : 169 ≤ N) (hM : M ≤ 43 * N) :
    ∃ m n : Noise, m.p = star.p + 2.01 * noiseScale N ∧ n.p = star.p - 2.01 * noiseScale N ∧
      ∀ (d : (Fin M → Bool × Bool) → ProbDist Bool ℝ) (w : Noise),
        loss w ((D.gateLaw w).iid N) choose ≤ noiseScale N / 2 ∧
        noiseScale N / 2 <
          (loss m ((D.flagLaw m).iid M) d + loss n ((D.flagLaw n).iid M) d) / 2 := by
  have hn : 0 < N := by omega
  have hs := scale_positive hn
  have hh : 13 ≤ √(N : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact_mod_cast hN
  have hb : noiseScale N ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) hh
  have hl : 2.01 * noiseScale N < star.p := by linarith only [hb, Trial.peak_short.2.1]
  have hv : (M : ℝ) * (2.01 * noiseScale N) ^ 2 ≤ 702 / 4 := by
    have hm : (M : ℝ) ≤ 43 * (N : ℝ) := by exact_mod_cast hM
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (noiseScale N)), scale_squared hn]
  obtain ⟨m, n, hm, hl', hd⟩ := D.flag_risk (by positivity) hl hv
  refine ⟨m, n, hm, hl', fun d w => ⟨D.gate_risk w hn, ?_⟩⟩
  linarith only [hs, hd d]

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
