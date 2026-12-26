/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagContact

/-!
# Removing the common information term from the flag prices

The two marginal gains both start at I. Keep this term separate
so its uncertainty only enters once when two prices are compared.
All remaining logarithmic remainders are quadratic.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
open Real Set Rati.Learning

variable {x y z s : ℝ}

/-- Error of the linear approximation to the log loss of silence. -/
def rem (x : ℝ) := -log (1 - x) - x

theorem rem_nonneg (h : x < 1) : 0 ≤ rem x := by
  unfold rem
  linarith only [log_le_sub_one_of_pos (sub_pos.mpr h)]

private theorem rem_deriv (h : x < 1) : HasDerivAt rem (x / (1-x)) x := by
  have d := hasDerivAt_id' x
  have u := sub_pos.mpr h
  refine ((((d.const_sub 1).log u.ne').neg).sub d).congr_deriv ?_
  field_simp
  ring

theorem rem_lower (hx : 0 ≤ x) (h : x < 1) : x^2 / 2 ≤ rem x := by
  have e : rem 0 - 0^2 / 2 ≤ rem x - x^2 / 2 := by
    apply increasing (f := fun t => rem t - t^2 / 2) hx
    intro t ht
    have lt := ht.2.trans_lt h
    refine ⟨_,(rem_deriv lt).sub (((hasDerivAt_id' t).pow 2).div_const 2),?_⟩
    norm_num
    rw [le_div_iff₀ (sub_pos.mpr lt)]
    linarith only [sq_nonneg t]
  simpa [show rem 0 = 0 by simp [rem]] using e

private theorem bound_deriv (s : ℝ) (h : x < 1) :
    HasDerivAt (fun t => t^2 - 2*(1-s)*rem t) (2*x*(s-x)/(1-x)) x := by
  refine (((hasDerivAt_id' x).pow 2).sub ((rem_deriv h).const_mul (2*(1-s)))).congr_deriv ?_
  have p := sub_pos.mpr h
  field_simp
  ring

/-- The argument may be negative for a conditional silence probability. -/
theorem rem_upper (le : x ≤ s) (hs : 0 ≤ s) (lt : s < 1) :
    rem x ≤ x^2 / (2*(1-s)) := by
  let f := fun t => t^2 - 2*(1-s)*rem t
  have e : f 0 ≤ f x := by
    rcases le_total 0 x with hx|hx
    · apply increasing hx
      intro t ht
      have u := ht.2.trans le
      have d := u.trans_lt lt
      exact ⟨_,bound_deriv s d,div_nonneg
        (mul_nonneg (mul_nonneg zero_le_two ht.1) (sub_nonneg.mpr u)) (sub_nonneg.mpr d.le)⟩
    apply neg_le_neg_iff.mp
    apply increasing (f := fun t => -f t) hx
    intro t ht
    have d := (ht.2.trans hs).trans_lt lt
    exact ⟨_,(bound_deriv s d).neg,neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos zero_le_two ht.2)
        (sub_nonneg.mpr (ht.2.trans hs))) (sub_nonneg.mpr d.le))⟩
  rw [le_div_iff₀ (mul_pos two_pos (sub_pos.mpr lt)),mul_comm]
  have h : f 0 = 0 := by simp [f,rem]
  exact sub_nonneg.mp (h ▸ e : 0 ≤ f x)

/-- Log cost at density b with its linear term removed. -/
def excess (b : ℝ) := b * log b - b + 1

theorem excess_mono (hx : 1 ≤ x) (h : x ≤ y) : excess x ≤ excess y := by
  apply increasing h
  intro t ht
  have p := hx.trans ht.1
  have pt := zero_lt_one.trans_le p
  have d := hasDerivAt_id' t
  refine ⟨log t,?_,log_nonneg p⟩
  refine (((d.mul (d.log pt.ne')).sub d).add_const 1).congr_deriv ?_
  field_simp
  ring

def increment (n : Noise) (x y : ℝ) := marginalGain n x y - information n

theorem increment_eq (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (hy : y ∈ Icc (0 : ℝ) (1 / 4)) :
    let k := corr n
    let a := 1 - k
    let b := 1 + k
    increment n x y = -excess b * x + k^2*y - b*k*x*y +
      a/2 * rem (a*y) + b*(1/2-x)*rem (b*y) -
      (1-b*x)*rem (y-k*x/(1-b*x)) := by
  let b := 1 + corr n
  have p := miss_pos n hx
  have e : Weak.quiet n x y / (1-b*x) = 1-(y-corr n*x/(1-b*x)) := by
    rw [div_eq_iff p.ne']
    have e := div_mul_cancel₀ (corr n*x) p.ne'
    unfold Weak.quiet b
    linarith only [e]
  have l := log_div (quiet_pos n hx hy).ne' p.ne'
  rw [e] at l
  have s : (1-b*x)*(corr n*x/(1-b*x)) = corr n*x := mul_div_cancel₀ _ p.ne'
  simp only [increment,marginalGain,← l,excess,rem]
  unfold b at *
  linarith only [s]

theorem adjustment_eq (n : Noise) (x : ℝ) :
    let k := corr n
    let a := 1 - k
    let b := 1 + k
    adjustment n x = (1+k^2)*x + a/2*rem (a*x) + b/2*rem (b*x) := by
  simp only [adjustment,rem]
  ring

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
