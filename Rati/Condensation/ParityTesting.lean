/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityVary
import Rati.Condensation.ParityScreen

/-!
# Distinguishing nearby noise levels

For comparisons to the transition or above, two times the square
root of the sample size is a uniform Lipschitz constant on all
bounded acceptance probabilities in the fixed conditional family.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Experiment
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable (e : Experiment n μ x b)

open Priority

def critical : Noise :=
  ⟨star.p,by linarith only [star_ge],star.noise.2.trans (by norm_num [pHi])⟩

private theorem binary (n m : Noise) :
    klDiv (flips n).p (flips m).p ≤ (n.p - m.p)^2 / (m.p * (1 - m.p)) := by
  have a := n.pos
  have c := m.pos
  have d : 0 < 1 - n.p := by linarith only [n.small]
  have f : 0 < 1 - m.p := by linarith only [m.small]
  rw [klDiv,Fintype.sum_bool]
  change n.p * log (n.p / m.p) + (1-n.p) * log ((1-n.p)/(1-m.p)) ≤ _
  refine le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos a c)) a.le)
    (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos d f)) d.le)) ?_
  apply le_of_eq
  field_simp
  ring

theorem kl_bound (n m : Noise) (above : star.p ≤ m.p) :
    klDiv (flips n).p (flips m).p ≤ 8 * (n.p - m.p)^2 := by
  have l := star_ge.trans above
  have low : 1/8 ≤ m.p * (1-m.p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr m.small.le),l]
  refine (binary n m).trans ?_
  rw [div_le_iff₀ (by linarith only [low])]
  linarith only [mul_le_mul_of_nonneg_left low (sq_nonneg (n.p-m.p))]

include e in
theorem testing (m : Noise) (above : star.p ≤ m.p) (N : ℕ) (g : (Fin N → E) → ℝ)
    (hg : ∀ w, g w ∈ Icc (0 : ℝ) 1) :
    |(μ.iid N).p.expect g - ((e.vary m).iid N).p.expect g| ≤
      2 * √(N : ℝ) * |n.p - m.p| := by
  refine (e.observed_flip.testing (flips m) N g hg).trans ?_
  rw [sqrt_le_iff,mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg N),sq_abs]
  exact ⟨by positivity,by linarith only [
    mul_le_mul_of_nonneg_left (kl_bound n m above) (Nat.cast_nonneg (α := ℝ) N)]⟩

include e in
/-- A one-sided probability guarantee just above the crossing extends
to the crossing itself, with a quantitative bound on the other side. -/
theorem limit_above (N : ℕ) (g : (Fin N → E) → ℝ) (hg : ∀ w, g w ∈ Icc (0 : ℝ) 1)
    {δ : ℝ} (h : ∀ m : Noise, star.p < m.p → ((e.vary m).iid N).p.expect g ≤ δ) :
    (μ.iid N).p.expect g ≤ δ + 2 * √(N : ℝ) * |n.p - star.p| := by
  let r := 2 * √(N : ℝ)
  have rp : 0 ≤ r := by unfold r; positivity
  have high : 0 < 1/2 - star.p := sub_pos.mpr critical.small
  apply le_of_forall_pos_le_add
  intro ε pos
  have d := div_pos pos (show 0 < r + 1 by linarith only [rp])
  obtain ⟨t,lo,up⟩ := exists_between (lt_min high d)
  have lt := (lt_min_iff.mp up).1
  have hε := (lt_div_iff₀ (by linarith only [rp] : 0 < r+1)).mp (lt_min_iff.mp up).2
  let m : Noise := ⟨star.p + t,add_pos critical.pos lo,by linarith only [lt]⟩
  have more : star.p < m.p := lt_add_of_pos_right _ lo
  have near : |n.p - m.p| ≤ |n.p - star.p| + t := by
    refine le_trans (abs_sub_le n.p star.p m.p) ?_
    rw [abs_sub_comm star.p,abs_of_pos (sub_pos.mpr more)]
    simp [m]
  have a := (abs_le.mp (e.testing m more.le N g hg)).2
  change _ ≤ δ + r * |n.p - star.p| + ε
  change _ ≤ r * _ at a
  linarith only [a,h m more,hε,lo,mul_le_mul_of_nonneg_left near rp]

end Rati.Condensation.NoisyParity.Refined.Experiment
