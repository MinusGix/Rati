/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryOnset

/-!
# Hardest noise for a common binary mask
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Diagonal

variable {n m : Noise}

private theorem message_bound (high : crossing.p ≤ n.p) :
    entropy n.p (bias n) (bias n) ≤ 1 / 2 := by
  have hq := Ioo_subset_Icc_self (bias_mem n)
  have a := (left_anti n hq.1 hq).trans_eq (left_zero _ _)
  have e := joint_bias n high
  have h := binEntropy_strictMonoOn.monotoneOn (by norm_num)
    ⟨n.pos.le,by linarith [n.small]⟩ (show 0.15 ≤ n.p by
      linarith only [high,Binary.Anchor.narrow.1])
  rw [joint] at e
  rw [side_bias] at a e
  linarith only [e,a,h,Dilution.log_cap,Dilution.entropy_window.1,(mem n).2]

/-- Even under the equal-mark constraint the ordered value strictly
decreases above its crossing. Thin both announcements, then raise the
smaller second mark to the first. Only the first mark controls the
larger singleton at the resulting diagonal point. -/
theorem Priority.Diagonal.value_falls (high : crossing.p ≤ n.p) (up : n.p < m.p) :
    value m < value n := by
  have cap : bias n ≤ 0.15 := (Binary.Anchor.ceiling high).trans
    (Binary.Anchor.range.2.trans (by norm_num))
  have lo : 0.15 ≤ n.p := by linarith only [high,Binary.Anchor.narrow.1]
  obtain ⟨x,hx,y,hy,b,lt⟩ := Dilution.improve_ratio lo up ⟨(bias_mem n).1,le_rfl⟩
    cap (message_bound high)
  have yx := le_of_mul_le_mul_right b (bias_mem n).1
  have j : joint m.p x x ≤ joint m.p x y := by
    rcases hx.2.eq_or_lt with eq|low
    · rw [eq,joint_one,joint_one]
    exact (joint_strict_right m low).antitoneOn hy.2 hx.2 yx
  rw [(Diagonal.optimal_iff n high (Ioo_subset_Icc_self (bias_mem n))).mpr rfl] at lt
  apply (Diagonal.lower m hx).trans_lt
  rw [cost_eq m hx]
  exact (max_le_max (le_max_right _ _) j).trans_lt lt

/-- The worst possible noise for a common binary law is the second
crossing. Beyond the verified equality interval the ordered tests
still give an upper bound, which suffices to exclude another peak. -/
theorem binary_peak (n : Noise) :
    commonValue Bool n.p ≤ binEntropy crossing.p / 2 ∧
      (commonValue Bool n.p = binEntropy crossing.p / 2 ↔ n.p = crossing.p) := by
  rcases lt_trichotomy n.p crossing.p with low|eq|high
  · have h := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
      ⟨crossing.pos.le,by linarith [crossing.small]⟩ low
    have u := ((common_bounds n Bool).2.trans (min_le_left _ _)).trans_lt
      (div_lt_div_of_pos_right h (by norm_num : (0:ℝ) < 2))
    exact ⟨u.le,iff_of_false u.ne low.ne⟩
  · rw [(binary_equal_iff n).mpr (eq.trans binaryOnset_eq_crossing.symm).le,
      target_eq n (eq.le.trans before_17.le),eq]
    simp
  have h := ((common_le_diagonal n).trans_lt (Diagonal.value_falls le_rfl high)).trans_eq
    (Binary.Anchor.critical.trans Binary.Anchor.gate)
  exact ⟨h.le,iff_of_false h.ne high.ne'⟩

open Rati.Condensation.Bracket in
theorem binary_peak_bracket :
    commonValue Bool crossing.p ∈ Ioo (0.219925758846261779 : ℝ) 0.219925758846261782 := by
  have a : Holds ⟨0.219925758846261779,0.219925758846261779⟩
      ((0.219925758846261779 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have b : Holds ⟨0.219925758846261782,0.219925758846261782⟩
      ((0.219925758846261782 : ℚ) : ℝ) := ⟨le_rfl,le_rfl⟩
  have l := a.lt ((binary_spec (show Diagonal.lo ∈ Ioo (0:ℚ) 1 by decide +kernel)).scale
    (show (0:ℚ) ≤ 1/2 by norm_num)) (by decide +kernel)
  have r := ((binary_spec (show Diagonal.hi ∈ Ioo (0:ℚ) 1 by decide +kernel)).scale
    (show (0:ℚ) ≤ 1/2 by norm_num)).lt b (by decide +kernel)
  have s : crossing.p ∈ Icc (0:ℝ) 2⁻¹ :=
    ⟨crossing.pos.le,by linarith only [crossing.small]⟩
  have x := binEntropy_strictMonoOn (by norm_num [Diagonal.lo]) s Diagonal.bracket.1
  have y := binEntropy_strictMonoOn s (by norm_num [Diagonal.hi]) Diagonal.bracket.2
  rw [(binary_peak crossing).2.mpr rfl]
  norm_num at l r ⊢
  constructor <;> linarith only [l,r,x,y]

end Rati.Condensation.NoisyParity.Masks
