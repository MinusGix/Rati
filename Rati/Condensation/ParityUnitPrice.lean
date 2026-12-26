/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySilenceBounds
import Rati.Condensation.ParityFlagScale

/-!
# Cost of a uniform mark near the entropy scale

The estimates keep additive errors independent of the noise,
even when the surprise of a report is unbounded.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

/-- Entropy per unit mass in the leading approximation. -/
def unitPrice (a : ℝ) := 1 - log a

theorem unitPrice_mul (x : ℝ) : x * unitPrice x = envelope x := (envelope_eq x).symm

variable {n : Noise} {a : ℝ}

/-- Keep the factor from conditioning on the same bit. It tends to
one fast enough that it adds a bounded error to the unit price. -/
theorem corr_depth (weak : corr n ≤ 1 / 32) :
    corr n * (1 + depth n) ≤ 0.4 := by
  have k := corr_pos n
  have d := depth_pos n
  have e : 0 < 1 + depth n := by linarith
  have c := corr_sq_le n
  rw [info_depth] at c
  have bound := log_le_log (pow_pos k 2) c
  rw [log_pow,log_mul (by norm_num) (mul_pos (scale_mem n).1 e).ne',
    log_mul (scale_mem n).1.ne' e.ne'] at bound
  have u := log_le_sub_one_of_pos (show 0 < (1 + depth n) / 8 by positivity)
  rw [log_div e.ne' (by norm_num)] at u
  have ln4 : log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num,log_pow]
    norm_num
    linarith only [ln_two.2]
  have ln8 : log 8 ≤ 2.1 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num,log_pow]
    norm_num
    linarith only [ln_two.2]
  have neg : -corr n * log (corr n) ≤ 3.5 / 32 := by
    have h := envelope_gap k (by norm_num : (0:ℝ) < (2 ^ 5)⁻¹)
    rw [envelope_eq,envelope_eq,log_inv,log_pow] at h
    norm_num at h
    linarith only [h,weak,ln_two.2,
      mul_nonneg (sub_nonneg.mpr weak) (show 0 ≤ 5 * log 2 - 1 by linarith only [ln_two.1])]
  have eq : log (scale n) = -depth n := by simp [depth]
  rw [eq] at bound
  norm_num at bound
  have b : 0.875 * depth n ≤ 2.625 - 2 * log (corr n) := by
    linarith only [bound,u,ln4,ln8]
  linarith only [mul_le_mul_of_nonneg_left b k.le,neg,weak]

structure MarkRange (n : Noise) (a : ℝ) : Prop where
  weak : corr n ≤ 1 / 32
  lower : scale n ≤ a
  upper : a ≤ 2 * scale n

namespace MarkRange
variable (h : MarkRange n a)
include h

theorem pos : 0 < a := (scale_mem n).1.trans_le h.lower

theorem small : a ≤ 1 / 4096 := by linarith only [h.upper,VeryHigh.small h.weak]

theorem deep : 9 ≤ unitPrice a := by
  have l := log_le_log h.pos (h.small.trans (by norm_num : (1:ℝ) / 4096 ≤ (2 ^ 12)⁻¹))
  rw [log_inv,log_pow] at l
  norm_num at l
  unfold unitPrice
  linarith only [l,ln_two.1]

theorem price_le : unitPrice a ≤ 1 + depth n := by
  unfold unitPrice depth
  linarith only [log_le_log (scale_mem n).1 h.lower]

theorem cost : information n ≤ a * unitPrice a := by
  rw [unitPrice_mul,← scale_eq]
  exact sub_nonneg.mp ((mul_nonneg (sub_nonneg.mpr h.lower)
    (show 0 ≤ -log a by have s := h.deep; unfold unitPrice at s; linarith only [s])).trans
    (envelope_gap (scale_mem n).1 h.pos))

theorem price_corr : corr n * unitPrice a ≤ 0.4 :=
  (mul_le_mul_of_nonneg_left h.price_le (corr_pos n).le).trans (corr_depth h.weak)

theorem cond {g : ℝ} (hg : g ∈ Icc (1 - corr n) (1 + corr n)) :
    a * g ∈ Ioc (0 : ℝ) (1 / 2) ∧
    binEntropy (a * g) ≤ a * g * (unitPrice a + 1 / 30) ∧
    binEntropy (a * g) ≤ a * (unitPrice a + 0.44) := by
  have lo : 31 / 32 ≤ g := by linarith only [hg.1,h.weak]
  have p : 0 < g := by linarith only [lo]
  have b : a * g ∈ Ioc (0 : ℝ) (1 / 2) := ⟨mul_pos h.pos p,by
    linarith only [mul_le_mul_of_nonneg_left hg.2 h.pos.le,
      mul_le_mul_of_nonneg_left h.weak h.pos.le,h.small]⟩
  have l : g⁻¹ ≤ 32 / 31 := by
    rw [← one_div,div_le_iff₀ p]
    linarith only [lo]
  have r := (entropy_bounds ⟨b.1.le,show a * g ≤ 1 by linarith only [b.2]⟩).2
  rw [envelope_eq,log_mul h.pos.ne' p.ne'] at r
  have k : binEntropy (a * g) ≤ a * g * (unitPrice a + 1 / 30) := by
    refine r.trans (mul_le_mul_of_nonneg_left ?_ b.1.le)
    unfold unitPrice
    linarith only [l,one_sub_inv_le_log_of_pos p]
  refine ⟨b,k,k.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  linarith only [h.price_corr,h.weak,mul_le_mul_of_nonneg_right hg.2
    (show 0 ≤ unitPrice a + 1 / 30 by linarith only [h.deep])]

end MarkRange

theorem side_pair (n : Noise) (a : ℝ) :
    side n.p (2 * a) =
      (binEntropy (a * (1 + corr n)) + binEntropy (a * (1 - corr n))) / 2 := by
  rw [side,show n.p * (2 * a) = a * (1 - corr n) by unfold corr; ring,
    show (1 - n.p) * (2 * a) = a * (1 + corr n) by unfold corr; ring,add_comm]

/-- Removing the linear information term makes the error quadratic. -/
theorem MarkRange.side_bounds (h : MarkRange n a) :
    envelope a - information n * a - 0.71 * a ^ 2 ≤ side n.p (2 * a) ∧
    side n.p (2 * a) ≤ envelope a - information n * a - a ^ 2 / 2 := by
  have lo : 1 - corr n ≤ 1 + corr n := by linarith only [corr_pos n]
  have l := (h.cond ⟨lo,le_rfl⟩).1
  have r := (h.cond ⟨le_rfl,lo⟩).1
  have b := entropy_quadratic (Ioc_subset_Icc_self l)
  have c := entropy_quadratic (Ioc_subset_Icc_self r)
  have eq : (envelope (a * (1 + corr n)) + envelope (a * (1 - corr n))) / 2 =
      envelope a - information n * a := by
    rw [envelope_eq,envelope_eq,envelope_eq,info_eq,
      log_mul h.pos.ne' (by linarith only [corr_pos n] : 1 + corr n ≠ 0),
      log_mul h.pos.ne' (sub_pos.mpr (corr_lt n)).ne']
    ring
  have u := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (corr_pos n).le h.weak 2) (sq_nonneg a)
  rw [side_pair]
  constructor
  · linarith only [b.1,c.1,eq,u,sq_nonneg a]
  linarith only [b.2,c.2,eq,sq_nonneg (a * corr n)]

end Rati.Condensation.NoisyParity.Masks.Weak
