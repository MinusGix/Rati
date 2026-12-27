/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesContamination

/-!
# Exactly how much arbitrary prior mass restores the tie?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning
namespace Uncertain

/-- Fraction of arbitrary prior mass that restores the tie after
the heavy disagreement reply disappears. -/
def tieFraction (n : Noise) :=
  (1 - (2-balanced n)*n.p) / ((2-balanced n)*(2-n.p)-1)

variable {n m : Noise} {c : ℝ}

theorem denominator (n : Noise) : 1 < (2-balanced n)*(2-n.p)-1 := by
  have h := mul_pos (sub_pos.mpr (balanced_mem n).2) (sub_pos.mpr n.small)
  linarith only [h,n.small,(balanced_mem n).2]

theorem fraction_mem (n : Noise) : tieFraction n ∈ Ioo (0 : ℝ) 1 := by
  have e := zero_lt_one.trans (denominator n)
  have p := mul_pos (balanced_mem n).1 n.pos
  rw [tieFraction,mem_Ioo,div_lt_one e]
  exact ⟨div_pos (by linarith only [p,n.small]) e,by linarith only [(balanced_mem n).2]⟩

theorem tie_iff (n : Noise) (c : ℝ) :
    total c / (2-balanced n) ≤ disagreement n c ↔ tieFraction n ≤ c := by
  have r : 0 < 2-balanced n := by linarith only [(balanced_mem n).2]
  rw [tieFraction,div_le_iff₀ r,div_le_iff₀ (zero_lt_one.trans (denominator n)),total,disagreement]
  constructor <;> intro h <;> linarith only [h]

theorem tie_lt (n : Noise) (c : ℝ) :
    total c / (2-balanced n) < disagreement n c ↔ tieFraction n < c := by
  have r : 0 < 2-balanced n := by linarith only [(balanced_mem n).2]
  rw [tieFraction,div_lt_iff₀ r,div_lt_iff₀ (zero_lt_one.trans (denominator n)),total,disagreement]
  constructor <;> intro h <;> linarith only [h]

theorem fraction_strict (r : n.p < m.p) : tieFraction m < tieFraction n := by
  have h := fraction_mem n
  apply (tie_lt m _).mp
  have e := (tie_iff n (tieFraction n)).mpr le_rfl
  have a : 0 < 2-balanced n := by linarith only [(balanced_mem n).2]
  have b : 0 < total (tieFraction n) := by unfold total; linarith only [h.1]
  refine (div_lt_div_of_pos_left b a (sub_lt_sub_left (balanced_strict n r) 2)).trans_le
    (e.trans ?_)
  exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith only [r] :
    n.p / 2 ≤ m.p / 2) (sub_nonneg.mpr h.2.le)) _

theorem late (r : Disclosure.heavy.limit.p < n.p) : rate n = balanced n :=
  after (order_limits.1.trans (order_limits.2.1.trans (order_limits.2.2.1.trans r))).le

/-- Any positive contamination eventually suffices. -/
theorem fraction_bound (r : Disclosure.heavy.limit.p < n.p) :
    tieFraction n < 2 * (1-2*n.p) := by
  have p : 0 < 1-(2-balanced n)*n.p := by
    linarith only [n.small,mul_pos (balanced_mem n).1 n.pos]
  have v := rate_lt_corr n
  rw [late r] at v
  have g := mul_lt_of_lt_one_right (balanced_mem n).1 (n.small.trans (by norm_num : (1:ℝ)/2 < 1))
  exact (div_lt_self p (denominator n)).trans (by linarith only [v,g])

theorem continuous_fraction {P : Type} [TopologicalSpace P] (f : P → Noise)
    (a : Continuous fun x => (f x).p) : Continuous fun x => tieFraction (f x) := by
  have b := continuous_balanced f a
  exact (continuous_const.sub ((continuous_const.sub b).mul a)).div
    (((continuous_const.sub b).mul (continuous_const.sub a)).sub continuous_const)
    fun x => (zero_lt_one.trans (denominator (f x))).ne'

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
