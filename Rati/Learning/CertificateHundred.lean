/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateOverlap

/-!
# A complete calibration curve with 100 positive readings

Every nonzero negative-input probability is at least one half.
The first seven observations use a discounted fraction. The
eighth uses a corrected estimate. From nine on, the answer is
the minimax coin error for a known negative row.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
open Set Real Filter Topology ProbDist CountSimulation

open CoinRisk

theorem price_hundred : price 100 = 1 / 484 := by
  have he : √(100:ℝ) = 10 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
    (by norm_num)
  norm_num [price,he]

theorem eight_risk : risk (1 / 2) 8 = (1 / 17) ^ 2 := by
  have he : √((1-1/2:ℝ)^8) = 1/16 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold risk weight
  rw [he]
  norm_num

theorem eight :
    IsLeast {r : ℝ | Feasible (1/2) 8 100 r} (risk (1/2) 8) := by
  refine ⟨⟨use (corrected (1/17)),fun K h => ?_⟩,?_⟩
  · rw [eight_risk]
    exact corrected_upper (by norm_num) (by decide) (by decide) h (by norm_num)
      (by norm_num) (by norm_num [slack]) (by norm_num)
  rintro r ⟨f,h⟩
  obtain ⟨K,hK,hk⟩ := sample_lower (d:=1/2) (by norm_num) f
  exact hk.trans (h K hK)

theorem ninth {m : ℕ} (hm : 9 ≤ m) :
    IsLeast {r : ℝ | Feasible (1/2) m 100 r} (1 / 484) := by
  rw [← price_hundred]
  refine ⟨(oracle_iff (by norm_num) (show 0 < m by omega) (by decide : 0 < 100)).mpr ?_,?_⟩
  · have he : √(100:ℝ) = 10 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr
      (by norm_num)
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hm
    rw [show (1-1/2:ℝ) = 1/2 by norm_num]
    norm_num [he] at h ⊢
    linarith
  rintro r ⟨f,h⟩
  exact (max_le_iff.mp (both_lower (by norm_num) (by decide) f h)).2

/-- Every count of negative examples, including zero. -/
theorem hundred (m : ℕ) :
    IsLeast {r : ℝ | Feasible (1/2) m 100 r}
      (if m ≤ 8 then risk (1/2) m else 1/484) := by
  split
  · rename_i h
    rcases h.eq_or_lt with rfl|hm
    · exact eight
    have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1-1/2)
      (by norm_num) (show m ≤ 7 by omega)
    apply plateau_sharp Bool (by norm_num) (by decide)
    norm_num at ht ⊢
    linarith
  exact ninth (by omega)

end Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
