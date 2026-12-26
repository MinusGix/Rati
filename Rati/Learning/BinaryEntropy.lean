/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Entropy between variance and the geometric mean

For masses a and b, their entropy times their total mass is at most
2 log(2) √(ab). On the positive quadrant equality holds exactly at
a = b. Normalize the larger mass to one and write r² for the other.
The ratio of entropy to r increases strictly up to the balanced pair.
Dividing by the variance gives a decreasing ratio and a matching
lower bound with the same equality point.
-/

@[expose] public section
namespace Rati.Learning
open Real Set

noncomputable section

private def ratio (r : ℝ) := (negMulLog (r * r) - negMulLog (1 + r * r)) / r

private theorem slope {r : ℝ} (h : 0 < r) :
    HasDerivAt ratio
      ((-(r * r) * log (r * r) - (1 - r * r) * log (1 + r * r)) / r ^ 2) r := by
  have x := hasDerivAt_id' r
  have y := x.mul x
  have a := (hasDerivAt_negMulLog (mul_pos h h).ne').comp (h := fun t => t * t) r y
  have b := (hasDerivAt_negMulLog (by positivity : (1 + r * r : ℝ) ≠ 0)).comp
    (h := fun t => 1 + t * t) r (y.const_add 1)
  apply ((a.sub b).div x h.ne').congr_deriv
  simp only [Pi.sub_apply,Function.comp_apply,negMulLog]
  ring

private theorem growing : StrictMonoOn ratio (Ioc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun r h => (slope h.1).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioc]
  intro r h
  have p := mul_pos h.1 h.1
  have u := (mul_le_of_le_one_right h.1.le h.2.le).trans_lt h.2
  rw [(slope h.1).deriv]
  apply div_pos _ (pow_pos h.1 _)
  linarith only [mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos p u.ne) p,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (add_pos zero_lt_one p))
      (sub_nonneg.mpr u.le)]

private theorem strict_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (lt : b < a) :
    negMulLog a + negMulLog b - negMulLog (a + b) < 2 * log 2 * √(a * b) := by
  let r := √(b / a)
  have p : 0 < r := sqrt_pos.mpr (div_pos hb ha)
  have k : r < 1 := (sqrt_lt' zero_lt_one).mpr (by simpa using (div_lt_one ha).mpr lt)
  have l := growing ⟨p,k.le⟩ (right_mem_Ioc.mpr zero_lt_one) k
  have e : ratio 1 = 2 * log 2 := by norm_num [ratio,negMulLog]
  rw [e,ratio,div_lt_iff₀ p] at l
  have m : a * (r * r) = b := by
    rw [show r * r = b / a from mul_self_sqrt (div_pos hb ha).le,mul_div_cancel₀ _ ha.ne']
  have d : √(a * b) = a * r := by
    rw [← m,← mul_assoc,← mul_assoc,mul_assoc (a * a),
      sqrt_mul (mul_pos ha ha).le,sqrt_mul_self ha.le,sqrt_mul_self p.le]
  have scale : negMulLog a + negMulLog b - negMulLog (a+b) =
      a * (negMulLog (r * r) - negMulLog (1 + r * r)) := by
    rw [← m,show a + a * (r * r) = a * (1 + r * r) by ring,
      negMulLog_mul a (r * r),negMulLog_mul a (1 + r * r)]
    ring
  rw [scale,d]
  linarith only [mul_lt_mul_of_pos_left l ha]

/-- The sharp bound includes the cases of zero mass and the equality test. -/
theorem binary_mass_entropy {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog a + negMulLog b - negMulLog (a + b) ≤ 2 * log 2 * √(a * b) ∧
    (negMulLog a + negMulLog b - negMulLog (a + b) = 2 * log 2 * √(a * b) ↔
      a = 0 ∨ b = 0 ∨ a = b) := by
  rcases ha.eq_or_lt with e|p
  · simp [← e]
  rcases hb.eq_or_lt with e|q
  · simp [← e]
  rcases lt_trichotomy a b with l|e|l
  · have h := strict_ratio q p l
    rw [add_comm b a,mul_comm b a,add_comm (negMulLog b)] at h
    exact ⟨h.le,iff_of_false h.ne (by simp [p.ne',q.ne',l.ne])⟩
  · subst b
    rw [sqrt_mul_self ha,← two_mul a,negMulLog_mul]
    have e : negMulLog a + negMulLog a - (a * negMulLog 2 + 2 * negMulLog a) =
        2 * log 2 * a := by unfold negMulLog; ring
    simp [e]
  have h := strict_ratio p q l
  exact ⟨h.le,iff_of_false h.ne (by simp [p.ne',q.ne',l.ne'])⟩

theorem binary_entropy_le_log_two_sqrt {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    binEntropy t ≤ 2 * log 2 * √(t * (1 - t)) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simpa using (binary_mass_entropy ht (sub_nonneg.mpr lt)).1

private def scaled (z : ℝ) := (1 + z) * (negMulLog z - negMulLog (1 + z)) / z

private theorem scaled_slope {z : ℝ} (p : 0 < z) :
    HasDerivAt scaled ((z * z * (-log z) - (1 - z) * (1 + z) * log (1 + z)) / z ^ 2) z := by
  have x := hasDerivAt_id' z
  have y := x.const_add 1
  have a := hasDerivAt_negMulLog p.ne'
  have b := (hasDerivAt_negMulLog (add_pos zero_lt_one p).ne').comp z y
  apply ((y.mul (a.sub b)).div x p.ne').congr_deriv
  simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,negMulLog]
  ring

/-- Dividing by variance instead of its square root reverses the
monotonicity. The inequalities for log at z and 1 + z suffice. -/
private theorem decreasing : StrictAntiOn scaled (Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    (fun z h => (scaled_slope h.1).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioc]
  intro z h
  have p := h.1
  have a := log_lt_sub_one_of_pos (inv_pos.mpr p) (by simpa using h.2.ne)
  rw [log_inv] at a
  have b := one_sub_inv_le_log_of_pos (add_pos zero_lt_one p)
  have e : z * z * (z⁻¹ - 1) = z * (1 - z) := by field_simp
  have f : (1 - z) * (1 + z) * (1 - (1 + z)⁻¹) = z * (1 - z) := by field_simp; ring
  rw [(scaled_slope p).deriv]
  apply div_neg_of_neg_of_pos _ (pow_pos p _)
  linarith only [e,f,mul_lt_mul_of_pos_left a (mul_pos p p),
    mul_le_mul_of_nonneg_left b (mul_pos (sub_pos.mpr h.2) (add_pos zero_lt_one p)).le]

private theorem strict_scaled {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (lt : b < a) :
    4 * log 2 * a * b < (a + b) * (negMulLog a + negMulLog b - negMulLog (a + b)) := by
  let z := b / a
  have p := div_pos hb ha
  have k := (div_lt_one ha).mpr lt
  have h := decreasing ⟨p,k.le⟩ (right_mem_Ioc.mpr zero_lt_one) k
  have e : scaled 1 = 4 * log 2 := by norm_num [scaled,negMulLog]; ring
  rw [e,scaled,lt_div_iff₀ p] at h
  have u : 4 * log 2 * z < (1 + z) * (negMulLog z - negMulLog (1 + z)) := h
  have m : a * z = b := mul_div_cancel₀ _ ha.ne'
  have s : negMulLog a + negMulLog b - negMulLog (a + b) =
      a * (negMulLog z - negMulLog (1 + z)) := by
    rw [← m,show a + a * z = a * (1 + z) by ring,negMulLog_mul a z,negMulLog_mul a (1 + z)]
    ring
  rw [s,← m]
  linarith only [mul_lt_mul_of_pos_left u (mul_pos ha ha)]

/-- Total mass times posterior entropy is bounded below by
4 log(2) times total mass times posterior variance. -/
theorem binary_mass_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * log 2 * (a * b / (a + b)) ≤ negMulLog a + negMulLog b - negMulLog (a + b) := by
  rcases ha.eq_or_lt with e|p
  · simp [← e]
  rcases hb.eq_or_lt with e|q
  · simp [← e]
  rw [← mul_div_assoc,div_le_iff₀ (add_pos p q)]
  rcases lt_trichotomy a b with l|e|l
  · have h := strict_scaled q p l
    rw [add_comm b a] at h
    linarith only [h]
  · subst b
    rw [← two_mul a,negMulLog_mul]
    unfold negMulLog
    exact le_of_eq (by ring)
  linarith only [strict_scaled p q l]

theorem variance_le_binary_entropy {t : ℝ} (ht : 0 ≤ t) (lt : t ≤ 1) :
    4 * log 2 * (t * (1 - t)) ≤ binEntropy t := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simpa using binary_mass_lower ht (sub_nonneg.mpr lt)

end
end Rati.Learning
