/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelOutput

/-!
# A row bound for the price of a reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local Parallel TwoReader

variable {J B : Type} [Fintype J] [Fintype B]
  (n : Noise) (y : Axis J) (g : J → B)

/-- Entropy of one local message, given the bit at the opposite end. -/
def rowPrice (b : Bool) := ∑ z, negMulLog (Local.chance n y (hit g z) b)

theorem row_nonneg (b : Bool) : 0 ≤ rowPrice n y g b := by
  refine Finset.sum_nonneg (fun z _ => ?_)
  have m := mix_mem n (rate_mem y (hit g z) b) (rate_mem y (hit g z) (!b))
  exact negMulLog_nonneg m.1 m.2

/-- Concavity with unused weight at zero. -/
theorem dilute {a b x z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1)
    (hx : 0 ≤ x) (hz : 0 ≤ z) :
    a * negMulLog x + b * negMulLog z ≤ negMulLog (a*x + b*z) := by
  rcases (add_nonneg ha hb).eq_or_lt with h|h
  · have u : a = 0 := by linarith only [h,ha,hb]
    have v : b = 0 := by linarith only [h,ha,hb]
    simp [u,v]
  have c := concaveOn_negMulLog.2 (mem_Ici.mpr hx) (mem_Ici.mpr hz)
    (div_nonneg ha h.le) (div_nonneg hb h.le) (by rw [← add_div,div_self h.ne'])
  have d := concaveOn_negMulLog.2
    (mem_Ici.mpr (show 0 ≤ a/(a+b)*x + b/(a+b)*z by positivity))
    (mem_Ici.mpr le_rfl) h.le (sub_nonneg.mpr hs) (by ring)
  simp only [smul_eq_mul,negMulLog_zero,mul_zero,add_zero] at c d
  have e (u v : ℝ) : (a+b)*(a/(a+b)*u+b/(a+b)*v) = a*u+b*v := by
    rw [mul_add,←mul_assoc,←mul_assoc (a+b),mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
  have k := (mul_le_mul_of_nonneg_left c h.le).trans d
  rwa [e,e] at k

/-- Without a label of marginal mass above one half, each row
separately costs at least as much as sending the bit. -/
theorem row_floor (h : ∀ z, y.marginal.mass g z ≤ 1 / 2) (b : Bool) :
    binEntropy n.p ≤ rowPrice n y g b := by
  calc
    _ = ∑ z, (output y g b z * negMulLog (1-n.p) +
        output y g (!b) z * negMulLog n.p) := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,output_sum,output_sum,
        one_mul,one_mul,add_comm,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      have k : output y g b z + output y g (!b) z ≤ 1 := by
        have l := output_total y g z
        cases b <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [l,h z]
      have a := dilute (output_mem y g b z).1 (output_mem y g (!b) z).1 k
        (show 0 ≤ 1-n.p by linarith only [n.small]) n.pos.le
      rw [mul_comm _ (1-n.p),mul_comm _ n.p] at a
      exact a

end Rati.Condensation.NoisyParity.Masks.Dialogue
