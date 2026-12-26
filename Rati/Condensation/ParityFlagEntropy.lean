/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRareGain

/-!
# The singleton cost of a majority flag

For an unmarked row, its rare frequency and the probability of a marked
column both lie below one half. Concavity bounds the entropy lost on
replacing the latter by the former. On a marked row discard the entire
contribution, which is small after averaging over the rows.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning

private theorem entropy_lower {x p k : ℝ} (hx : 0 < x) (hp : 0 < p) (le : p ≤ 2 * x)
    (small : p ≤ 1) (drift : |p - x| ≤ k * x) :
    envelope x - (p-x) * log x - k^2 * x - 4*x^2 ≤ binEntropy p := by
  have a := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hp hx))
    (mul_nonneg hx.le hp.le)
  rw [log_div hp.ne' hx.ne', mul_sub (x*p) (p/x), mul_one,
    mul_comm x p, mul_assoc p x (p/x), mul_div_cancel₀ _ hx.ne'] at a
  have b := pow_le_pow_left₀ (abs_nonneg _) drift 2
  rw [sq_abs] at b
  apply le_trans _ (entropy_bounds ⟨hp.le,small⟩).1
  rw [envelope_eq, envelope_eq]
  apply le_of_mul_le_mul_left _ hx
  linarith only [a,b,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le le 2) hx.le]

private theorem entropy_upper {x p : ℝ} (hx : 0 < x) (h : x ≤ 1 / 4)
    (a : x / 2 ≤ p) (b : p ≤ 2 * x) :
    binEntropy p ≤ 2 * (1 - log x) * p := by
  have pos : 0 < p := by linarith
  have d := log_le_log (half_pos hx) a
  rw [log_div hx.ne' two_ne_zero] at d
  have l : 1 - log p ≤ 2 * (1 - log x) := by
    linarith [log_small hx h,log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (entropy_bounds ⟨pos.le,by linarith⟩).2.trans ((le_of_eq (envelope_eq p)).trans
    ((mul_le_mul_of_nonneg_left l pos.le).trans_eq (mul_comm _ _)))

private theorem entropy_loss {p b L : ℝ} (hp : 0 < p) (small : p ≤ 1 / 2)
    (hb : b ∈ Icc (0 : ℝ) (1 / 2)) (pos : 0 ≤ L) (upper : binEntropy p ≤ L * p) :
    binEntropy p ≤ binEntropy b + L * |b-p| := by
  rcases le_total p b with le | le
  · have h := binEntropy_strictMonoOn.monotoneOn (show p ∈ Icc (0 : ℝ) 2⁻¹ by
      rw [← one_div]; exact ⟨hp.le,small⟩) (by rw [← one_div]; exact hb) le
    exact h.trans (le_add_of_nonneg_right (mul_nonneg pos (abs_nonneg _)))
  have mem : b ∈ segment ℝ p 0 := by
    rw [segment_symm, segment_eq_Icc hp.le]
    exact ⟨hb.1,le⟩
  obtain ⟨u,v,hu,hv,total,eq⟩ := mem
  have h := strictConcave_binEntropy.concaveOn.2
    (show p ∈ Icc (0 : ℝ) 1 from ⟨hp.le,by linarith⟩)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) hu hv total
  rw [eq] at h
  simp only [smul_eq_mul, binEntropy_zero, mul_zero, add_zero] at eq h
  rw [abs_of_nonpos (sub_nonpos.mpr le), ← eq]
  linarith only [h,mul_le_mul_of_nonneg_left upper hv,congrArg (· * binEntropy p) total,
    congrArg (· * (L*p)) total,congrArg binEntropy eq]

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- Conditional entropy of the binary event given the row. -/
def singleton := E.x.marginal.p.expect (fun i => binEntropy (E.freq i))

def chance (i : I) := (E.cond i).expect E.swap.majority

def localError (i : I) := (E.cond i).expect (fun j => |E.d (i,j) - E.union (i,j)|)

private theorem mean_chance : E.x.marginal.p.expect E.chance = E.swap.size :=
  (E.mean_row (fun w => E.swap.majority w.2)).symm.trans (E.mean_snd _)

theorem chance_drift (i : I) :
    |E.chance i - E.swap.size| ≤ corr n * E.swap.size := by
  rw [chance,marked_chance,add_sub_cancel_left,abs_mul,abs_mul,unit_spin,mul_one,
    abs_of_pos (corr_pos n)]
  exact mul_le_mul_of_nonneg_left E.swap.bias_le (corr_pos n).le

theorem loss (i : I) {L : ℝ} (pos : 0 ≤ L) (p : 0 < E.chance i)
    (h : E.chance i ≤ 1 / 2) (upper : binEntropy (E.chance i) ≤ L * E.chance i)
    (le : E.chance i ≤ 2 * E.swap.size) :
    binEntropy (E.chance i) ≤ binEntropy (E.freq i) +
      L * (E.localError i + 2 * E.swap.size * E.majority i) := by
  by_cases a : 1 / 2 ≤ E.freq i
  · rw [show E.majority i = 1 from ite_eq_left a,mul_one]
    have b : 0 ≤ E.localError i := mean_nonneg _ (fun _ => abs_nonneg _)
    exact upper.trans (le_add_of_nonneg_of_le
      (binEntropy_nonneg (E.freq_mem i).1 (E.freq_mem i).2)
      (mul_le_mul_of_nonneg_left (by linarith) pos))
  have z : E.majority i = 0 := ite_eq_right a
  have d : |E.freq i - E.chance i| ≤ E.localError i := by
    rw [freq, chance, ← ProbDist.expect_sub]
    apply mean_abs
    intro j
    simp [union,z]
  rw [z, mul_zero,add_zero]
  exact (entropy_loss p h ⟨(E.freq_mem i).1,(not_le.mp a).le⟩ pos upper).trans
    (by gcongr)

theorem flag_entropy (weak : corr n ≤ 1 / 2) (pos : 0 < E.swap.size)
    (small : E.swap.size ≤ 1 / 4) :
    envelope E.swap.size - corr n ^ 2 * E.swap.size - 4 * E.swap.size ^ 2 ≤
      E.singleton + 2 * (1 - log E.swap.size) *
        (E.error + 2 * E.swap.size * E.size) := by
  let x := E.swap.size
  have hl : 0 ≤ 2 * (1 - log x) := by unfold x; linarith [log_small pos small]
  have cell (i : I) :
      envelope x - (E.chance i - x) * log x - corr n ^ 2 * x - 4*x^2 ≤
        binEntropy (E.freq i) + 2 * (1 - log x) * (E.localError i + 2 * x * E.majority i) := by
    have d : |E.chance i - x| ≤ corr n * x := E.chance_drift i
    obtain ⟨a,b⟩ := abs_le.mp (d.trans (mul_le_mul_of_nonneg_right weak pos.le))
    have p : 0 < E.chance i := by unfold x at *; linarith
    have le : E.chance i ≤ 2 * x := by unfold x at *; linarith
    have cap : E.chance i ≤ 1 / 2 := by unfold x at *; linarith
    exact (entropy_lower pos p le (by linarith) d).trans
      (E.loss i hl p cap (entropy_upper pos small (by unfold x at *; linarith) le) le)
  have avg := E.x.marginal.p.expect_mono cell
  have err : E.x.marginal.p.expect E.localError = E.error :=
    (E.mean_row (fun w => |E.d w - E.union w|)).symm
  simp only [ProbDist.expect_sub, ProbDist.expect_mul_const, ProbDist.expect_const,
    ProbDist.expect_add, ProbDist.expect_const_mul, mean_chance, err, x,
    sub_self, zero_mul, sub_zero] at avg
  exact avg

private theorem cap_size (weak : corr n ≤ 1 / 32) (small : E.mass ≤ 2 * information n)
    (cheap : E.singleton ≤ information n) (order : E.size ≤ E.swap.size) :
    E.swap.size ≤ scale n + 11 * E.swap.size ^ 2 + 5 / 2 * E.error := by
  rcases le_or_gt E.swap.size (scale n) with h | h
  · linarith only [h,sq_nonneg E.swap.size,E.error_nonneg]
  have p := (scale_mem n).1.trans h
  have le : E.swap.size ≤ 1 / 4 :=
    (show E.swap.size ≤ E.width from le_max_right _ _).trans
      ((E.width_small weak small).trans (by norm_num))
  have a := E.flag_entropy (by linarith) p le
  have b := envelope_gap (scale_mem n).1 p
  rw [scale_eq] at b
  have c : log E.swap.size ≤ -4 := by
    have upper := (show E.swap.size ≤ E.width from le_max_right _ _).trans
      (E.width_small weak small)
    have u := log_le_log p (upper.trans (by norm_num : (1 : ℝ) / 256 ≤ (2 ^ 8)⁻¹))
    rw [log_inv, log_pow] at u
    norm_num at u
    linarith only [u,one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have d : information n ≤ E.swap.size * (1 - log E.swap.size) := by
    rw [← envelope_eq]
    linarith only [b,mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ -log E.swap.size by linarith)]
  have f := mul_le_mul_of_nonneg_right ((corr_sq_le n).trans
    (mul_le_mul_of_nonneg_left d (by norm_num : (0 : ℝ) ≤ 4))) p.le
  have g := mul_le_mul_of_nonneg_left order
    (show 0 ≤ (1 - log E.swap.size) * E.swap.size from mul_nonneg (by linarith) p.le)
  apply le_of_mul_le_mul_left _ (show 0 < -log E.swap.size by linarith)
  linarith only [a,b,cheap,f,g,mul_le_mul_of_nonneg_right c (sq_nonneg E.swap.size),
    mul_le_mul_of_nonneg_right c E.error_nonneg]

theorem width_entropy (weak : corr n ≤ 1 / 32) (small : E.mass ≤ 2 * information n)
    (a : E.singleton ≤ information n) (b : E.swap.singleton ≤ information n) :
    E.width ≤ scale n + 11 * E.width ^ 2 + 5 / 2 * E.error := by
  rcases le_total E.size E.swap.size with h | h
  · rw [width, max_eq_right h]
    exact E.cap_size weak small a h
  · rw [width, max_eq_left h, ← E.error_swap]
    exact E.swap.cap_size weak (E.mass_swap.trans_le small) b h

theorem cap_width (weak : corr n ≤ 1 / 32) (small : E.mass ≤ 2 * information n)
    (a : E.singleton ≤ information n) (b : E.swap.singleton ≤ information n) :
    E.width ≤ scale n + 20 * E.width ^ 2 + 4 * E.error := by
  linarith only [E.width_entropy weak small a b,sq_nonneg E.width,E.error_nonneg]

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
