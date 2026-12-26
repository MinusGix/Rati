/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformGain
import Rati.Condensation.ParitySilenceBounds

/-!
# Majority marks on the original reports

Measure misses and collisions before any independent seed is disclosed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

namespace UniformModel
variable (T : UniformModel n U E S)

/-- On a marked report a nonsilent message is at least as likely as silence. -/
def mark (i : Bool × U) : ℝ := if 1 / 2 ≤ T.freq i then 1 else 0

def active (e : E) := T.mark (T.row e)

def size := T.P.expect T.active

/-- Silent mass at marked reports. -/
def miss := T.P.expect (fun e => T.active e * (1 - T.rare e))

/-- Silent contribution to the singleton from marked reports only. -/
def penalty := T.P.expect (fun e => T.active e * negMulLog (1 - T.freq (T.row e)))

/-- Nonsilent mass with neither report marked. -/
def stray := T.P.expect (fun e => T.rare e * (1 - T.active e) * (1 - T.swap.active e))

/-- Nonsilent mass with both reports marked. -/
def overlap := T.P.expect (fun e => T.rare e * T.active e * T.swap.active e)

theorem mark_binary (i : Bool × U) : T.mark i = 0 ∨ T.mark i = 1 := by
  unfold mark
  split <;> simp

theorem mark_mem (i : Bool × U) : T.mark i ∈ Icc (0 : ℝ) 1 := by
  rcases T.mark_binary i with h|h <;> simp [h]

theorem active_mem (e : E) : T.active e ∈ Icc (0 : ℝ) 1 := T.mark_mem _

theorem active_binary (e : E) : T.active e = 0 ∨ T.active e = 1 := T.mark_binary _

theorem on {i} (h : T.mark i = 1) : 1 / 2 ≤ T.freq i := by simpa [mark] using h

theorem off {i} (h : T.mark i = 0) : T.freq i ≤ 1 / 2 := by
  exact le_of_not_ge (by simpa [mark] using h)

theorem nonneg {f : E → ℝ} (h : ∀ e, 0 ≤ f e) : 0 ≤ T.P.expect f :=
  (T.P.expect_const 0).symm.trans_le (T.P.expect_mono h)

theorem size_nonneg : 0 ≤ T.size := T.nonneg fun e => (T.active_mem e).1

theorem size_le : T.size ≤ 2 * T.mass := by
  rw [← T.mean_freq,← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro e
  unfold active
  rcases T.mark_binary (T.row e) with h|h
  · linarith only [h,(T.freq_mem (T.row e)).1]
  linarith only [h,T.on h]

theorem miss_nonneg : 0 ≤ T.miss :=
  T.nonneg fun e => mul_nonneg (T.active_mem e).1 (sub_nonneg.mpr (T.rare_mem e).2)

theorem stray_nonneg : 0 ≤ T.stray :=
  T.nonneg fun e => mul_nonneg (mul_nonneg (T.rare_mem e).1
    (sub_nonneg.mpr (T.active_mem e).2)) (sub_nonneg.mpr (T.swap.active_mem e).2)

theorem swap_stray : T.swap.stray = T.stray := by
  apply ProbDist.expect_congr
  intro e
  exact mul_right_comm _ _ _

theorem mass_le : T.mass ≤ T.size + T.swap.size + T.stray := by
  unfold mass size stray
  rw [swap_P,← ProbDist.expect_add,← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro e
  rcases T.rare_binary e with h|h <;> rcases T.active_binary e with a|a <;>
    rcases T.swap.active_binary e with b|b <;> norm_num [h,a,b]

theorem overlap_le (weak : corr n ≤ 1 / 32) :
    T.overlap ≤ (33 / 32) * (T.size * T.swap.size) := by
  refine le_trans ?_ ((T.upper T.mark T.swap.mark (fun i => (T.mark_mem i).1)
    (fun i => (T.swap.mark_mem i).1)).trans (mul_le_mul_of_nonneg_right
      (by linarith only [weak] : 1 + corr n ≤ 33 / 32)
      (mul_nonneg T.size_nonneg T.swap.size_nonneg)))
  apply ProbDist.expect_mono
  intro e
  rw [mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg (T.active_mem e).1 (T.swap.active_mem e).1)
    (T.rare_mem e).2

theorem miss_eq : T.miss =
    T.P.expect (fun e => T.active e * (1 - T.freq (T.row e))) := by
  simp only [miss,active,mul_sub,mul_one,ProbDist.expect_sub]
  simp_rw [mul_comm (T.mark _)]
  rw [T.rare_test]

theorem penalty_least : 0.65 * T.miss ≤ T.penalty := by
  rw [T.miss_eq,← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro e
  let i := T.row e
  change 0.65 * (T.mark i * (1 - T.freq i)) ≤ T.mark i * _
  rcases T.mark_binary i with h|h
  · simp [h]
  have q : 0 ≤ 1 - T.freq i := sub_nonneg.mpr (T.freq_mem i).2
  rw [h,one_mul,one_mul]
  change _ ≤ negMulLog (1 - T.freq i)
  rcases q.eq_or_lt with z|p
  · rw [← z]; simp
  have b := log_le_log p (show 1 - T.freq i ≤ (2:ℝ)⁻¹ by linarith only [T.on h])
  rw [log_inv] at b
  rw [negMulLog]
  linarith only [mul_le_mul_of_nonneg_left (show log (1 - T.freq i) ≤ -0.65 by
    linarith only [b,ln_two.1]) q]

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak
