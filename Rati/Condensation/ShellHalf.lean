/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ShellMode

/-!
# Rounding half a count

A level at the integer part of half a count is a binomial mode
at the corresponding unrounded frequency. The extra cost of a
half-integer is at most half a logarithm.
-/

noncomputable section
namespace Rati.Condensation.Law.Shell
open Real Set

variable {m k : ℕ}

theorem half_bounds (k : ℕ) :
    ((k/2:ℕ):ℝ) ≤ (k:ℝ)/2 ∧ (k:ℝ)/2 ≤ ((k/2:ℕ):ℝ) + 1/2 := by
  have a : 2 * ((k/2:ℕ):ℝ) ≤ k := by exact_mod_cast (show 2*(k/2) ≤ k by omega)
  have b : (k:ℝ) ≤ 2 * ((k/2:ℕ):ℝ) + 1 := by exact_mod_cast (show k ≤ 2*(k/2)+1 by omega)
  constructor <;> linarith

theorem half_mode {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (1 / 2))
    (e : (m : ℝ) * t = (k : ℝ) / 2) (h : k ≤ m) :
    log (factor m (k/2)) ≤ log (m+1 : ℝ) + ((k/2:ℕ):ℝ) * log (2*t) +
      ((m:ℝ)-((k/2:ℕ):ℝ)) * log (2*(1-t)) := by
  have u : t ∈ Ioo (0:ℝ) 1 := ⟨ht.1,by linarith only [ht.2]⟩
  have a : k/2 ≤ m := by omega
  apply factor_of_mode u a
  exact interval_mode u (by linarith only [e,ht.1,(half_bounds k).1])
    (by linarith only [e,ht.2,(half_bounds k).2]) a

theorem center_price (m : ℕ) : log (factor m (m/2)) ≤ log (m+1:ℝ) := by
  have h := half_mode (m:=m) (by norm_num : (1:ℝ)/2 ∈ Ioc 0 (1/2)) (by ring) (le_refl m)
  norm_num at h
  exact h

theorem half_price (h : k ≤ m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (e : (m : ℝ) * t = (k : ℝ) / 2) :
    log (factor m (k/2)) ≤ log (m+1:ℝ) + log (2*(m+1:ℝ)) / 2 + m * level t := by
  have a := log_nonneg (show (1:ℝ) ≤ m+1 by simp)
  have b := log_nonneg (show (1:ℝ) ≤ 2*(m+1:ℝ) by linarith only [Nat.cast_nonneg (α:=ℝ) m])
  by_cases hk : k = 0
  · subst k
    simp only [Nat.cast_zero,zero_div,mul_eq_zero] at e
    rcases e with hz|rfl
    · have := Nat.cast_eq_zero.mp hz
      subst m
      norm_num [factor] at b ⊢
      linarith
    simp [factor,level,log_pow]
    linarith only [a,b]
  have c : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hp : 0 < t := lt_of_le_of_ne ht.1 (by
    intro ne
    rw [← ne,mul_zero] at e
    linarith only [e,c])
  have hf : 0 < 1-t := by linarith only [ht.2]
  have z : log (2*(1-t)) - log (2*t) ≤ log (2*(m+1:ℝ)) := by
    rw [← log_div (by positivity) (by positivity)]
    refine log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith only [e,c,hp]
  have cost := mul_le_mul_of_nonneg_left z (sub_nonneg.mpr (half_bounds k).1)
  have top := mul_le_mul_of_nonneg_right
    (show (k:ℝ)/2-((k/2:ℕ):ℝ) ≤ 1/2 by linarith only [(half_bounds k).2]) b
  unfold level
  rw [mul_add (m:ℝ),← mul_assoc (m:ℝ),← mul_assoc (m:ℝ) (1-t),mul_sub,mul_one,e]
  linarith only [half_mode ⟨hp,ht.2⟩ e h,cost,top]

end Rati.Condensation.Law.Shell
