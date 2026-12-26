/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryOnset
import Rati.Condensation.ParitySymmetricDrop
import Rati.Condensation.ParitySymmetricValue

/-!
# Hardest noise for a common binary mask
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Diagonal

variable {n m : Noise}

/-- Both models follow the same decreasing curve once the gate loses. -/
theorem Priority.Diagonal.value_falls (high : crossing.p ≤ n.p) (up : n.p < m.p) :
    value m < value n := by
  have cap : balanced n ≤ 2 / 9 := by
    rw [balance_eq n high]
    exact (Binary.Anchor.ceiling high).trans (Binary.Anchor.range.2.trans (by norm_num))
  have h := balanced_falls cap up
  rwa [balancedCost,balancedCost,balance_eq n high,balance_eq m (high.trans up.le),
    side_bias,side_bias] at h

/-- The worst possible noise for a common binary law is the second
crossing. An ordered-test upper bound suffices to exclude another
peak independently of the full converse. -/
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
