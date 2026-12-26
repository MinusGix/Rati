/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWeakSignal
import Rati.Condensation.ParityPinning

/-!
# Two identical binary masks suffice to first order

A one-sided flag reveals at least its probability times the mutual
information of the reports. The second flag retains at least the same
bound scaled by the probability that the first mask was unmarked.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Priority

variable (n : Noise) {q r : ℝ}

/-- The gain on a one-sided disclosure includes the contribution of
the announcing outcome, even if we discard the contribution of silence. -/
theorem side_gain (hq : q ∈ Icc (0 : ℝ) 1) :
    information n * (q / 2) ≤ binEntropy (q / 2) - side n.p q := by
  have a : 0 ≤ 1 - n.p * q := by
    linarith [mul_le_of_le_one_right n.pos.le hq.2, n.small]
  have b : 0 ≤ 1 - (1 - n.p) * q := by
    linarith [mul_le_of_le_one_right (show 0 ≤ 1 - n.p by linarith [n.small]) hq.2, n.pos]
  have h := concaveOn_negMulLog.2 (mem_Ici.mpr a) (mem_Ici.mpr b)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (1 - n.p*q) + 1 / 2 * (1 - (1-n.p)*q) = 1 - q/2 by ring] at h
  have eq : negMulLog (q / 2) = (negMulLog q + q * log 2) / 2 := by
    rw [div_eq_mul_inv, negMulLog_mul, show negMulLog 2⁻¹ = log 2 / 2 by
      rw [negMulLog, log_inv]; ring]
    ring
  rw [information, side]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, eq, negMulLog_mul]
  linarith only [h]

private theorem second_gain (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    (1-q) * (binEntropy (r / 2) - side n.p r) ≤
      entropy n.p q r - binEntropy (q / 2) - Priority.left n.p q r := by
  let u := 1 - q/2
  have pos : 0 < u := by unfold u; linarith [hq.2]
  have a : r / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have b : n.p * r ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg n.pos.le hr.1,
    (mul_le_of_le_one_right n.pos.le hr.2).trans (by linarith [n.small])⟩
  have c := strictConcave_binEntropy.concaveOn.2 a b
    (div_nonneg (sub_nonneg.mpr hq.2) pos.le) (div_nonneg (div_nonneg hq.1 two_pos.le) pos.le)
    (by rw [← add_div, show 1-q+q/2 = u by unfold u; ring, div_self pos.ne'])
  simp only [smul_eq_mul] at c
  rw [show (1-q)/u*(r/2) + q/2/u*(n.p*r) = second n.p q r / u by
    unfold second; ring] at c
  have h := mul_le_mul_of_nonneg_left c pos.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ pos.ne', ← mul_assoc,
    mul_div_cancel₀ _ pos.ne'] at h
  have eq : entropy n.p q r - binEntropy (q / 2) = u * binEntropy (second n.p q r / u) := by
    have k := pair_eq (show 0 < second n.p q r + (u - second n.p q r) by linarith)
    rw [add_sub_cancel, pairEntropy, add_sub_cancel] at k
    rw [← k, entropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold u
    ring
  rw [eq, Priority.left, side]
  linarith only [h]

/-- The joint excess drops by at least the information times half the
probability that at least one mask is marked. -/
theorem joint_gain (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    information n * ((q + r - q*r) / 2) ≤ information n - joint n.p q r := by
  have h := mul_le_mul_of_nonneg_left (side_gain n hr) (sub_nonneg.mpr hq.2)
  have eq : information n - joint n.p q r =
      entropy n.p q r - Priority.left n.p q r - side n.p q := by
    rw [joint, information]
    ring
  rw [eq]
  linarith only [side_gain n hq, h, second_gain n hq hr]

/-- Use either mask independently with this same probability of a mark. -/
def equalMark := 2 * (scale n * (1 - 2 * scale n))

theorem equalMark_mem (small : scale n ≤ 1 / 4) : equalMark n ∈ Ioo (0 : ℝ) 1 := by
  have pos := (scale_mem n).1
  unfold equalMark
  exact ⟨mul_pos two_pos (mul_pos pos (by linarith)),by nlinarith⟩

/-- No fitting of two different biases is needed for this bound. -/
theorem equalMark_gain (small : scale n ≤ 1 / 4) :
    2 * information n * scale n * (1 - 3 * scale n) ≤
      information n - Priority.cost n.p (equalMark n) (equalMark n) := by
  let x := scale n * (1 - 2 * scale n)
  have pos := (scale_mem n).1
  have mem := Ioo_subset_Icc_self (equalMark_mem n small)
  have hx : 0 < x := mul_pos pos (by linarith)
  have le : x ≤ scale n := by unfold x; nlinarith
  have used : envelope x ≤ information n - information n * scale n := by
    have h := envelope_gap hx pos
    rw [← scale_eq n]
    have a := mul_le_mul_of_nonneg_left (log_small pos small) (sq_nonneg (scale n))
    rw [envelope_eq (scale n)] at h ⊢
    unfold x at *
    linarith only [h,a]
  have eq : equalMark n / 2 = x := mul_div_cancel_left₀ _ two_ne_zero
  have first : side n.p (equalMark n) ≤ information n - 2 * information n * x := by
    have a := side_gain n mem
    rw [eq] at a
    linarith only [a, used, (entropy_bounds (show x ∈ Icc (0 : ℝ) 1 from
      ⟨hx.le,le.trans (scale_mem n).2.le⟩)).2, mul_le_mul_of_nonneg_left le (info_pos n).le]
  have second : Priority.left n.p (equalMark n) (equalMark n) ≤ side n.p (equalMark n) := by
    have nonneg := binEntropy_nonneg
      (mul_nonneg (show 0 ≤ 1-n.p by linarith [n.small]) mem.1)
      ((mul_le_of_le_one_right (show 0 ≤ 1-n.p by linarith [n.small]) mem.2).trans
        (by linarith [n.pos]))
    rw [Priority.left, side]
    linarith only [mul_nonneg mem.1 nonneg]
  have a : 2 * information n * scale n * (1 - 3 * scale n) ≤
      information n * ((equalMark n + equalMark n - equalMark n * equalMark n) / 2) := by
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le le 2) (info_pos n).le
    rw [show equalMark n = 2*x from rfl]
    unfold x at *
    linarith only [b]
  have b : 2 * information n * scale n * (1 - 3 * scale n) ≤ 2 * information n * x := by
    unfold x
    linarith only [mul_nonneg (info_pos n).le (sq_nonneg (scale n))]
  rw [le_sub_comm, Priority.cost, max_le_iff, max_le_iff]
  exact ⟨⟨second.trans (first.trans (sub_le_sub_left b _)),first.trans (sub_le_sub_left b _)⟩,
    le_sub_comm.mp (a.trans (joint_gain n mem mem))⟩

theorem pin_gain (small : scale n ≤ 1 / 4) :
    2 * information n * scale n * (1 - 3 * scale n) ≤ information n - pinScore n := by
  have h := Ioo_subset_Icc_self (equalMark_mem n small)
  exact (equalMark_gain n small).trans (sub_le_sub_left
    ((pinScore_minimum n).2 (Or.inr ⟨_,h,_,h,rfl⟩)) _)

end Rati.Condensation.NoisyParity.Masks.Weak
