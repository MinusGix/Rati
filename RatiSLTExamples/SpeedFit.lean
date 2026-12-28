/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedWindow
import RatiSLTExamples.JointFit

/-!
# Decoding the speed from two rounded observations

The band and the lower bound on the magnitude are known at the time
of estimation. The code depends only on the upper speed and the horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryRegression Contrast Set

variable {n : ℕ} {δ a b : ℝ} {w : ℝ × ℝ}

theorem visible_compact (δ a b : ℝ) : IsCompact (visible δ a b) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_fst.abs)

theorem visible_nonempty (hab : a ≤ b) (hd : δ ≤ 1) : (visible δ a b).Nonempty :=
  ⟨(1,b), ⟨by norm_num, hab, le_rfl⟩, hd.trans (le_abs_self 1)⟩

theorem visible_width {v : ℝ × ℝ} (hw : w ∈ visible δ a b) (hv : v ∈ visible δ a b) :
    |w.2 - v.2| ≤ b - a := by
  rw [abs_le]
  constructor <;> linarith only [hw.1.2.1, hw.1.2.2, hv.1.2.1, hv.1.2.2]

theorem log_scale {x Q : ℝ} (hx : 0 ≤ x) (hQ : 0 < Q) :
    Real.log (1 + x) ≤ (1 + x / Q) * Real.log (1 + Q) := by
  have hy := one_add_mul_self_le_rpow_one_add (by linarith : -1 ≤ Q)
    (le_add_of_nonneg_right (by positivity : 0 ≤ x / Q))
  rw [add_mul, div_mul_cancel₀ _ hQ.ne'] at hy
  rw [← Real.log_rpow (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith only [hy, hQ])

theorem floor_error (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [Int.floor_le x, Int.lt_floor_add_one x]

theorem floor_mem {x : ℝ} (hx : |x| ≤ n) : ⌊x⌋ ∈ Icc (-((n : ℤ) + 1)) (n + 1) := by
  have hu : |(⌊x⌋ : ℝ)| ≤ n + 1 := by
    linarith only [abs_sub_abs_le_abs_sub (⌊x⌋ : ℝ) x, hx, floor_error x]
  exact abs_le.mp (by exact_mod_cast hu : |⌊x⌋| ≤ (n : ℤ) + 1)

theorem pair_counts (hb : 0 ≤ b) (a : Fin n → Bool) (j : Bool) :
    |observe (pair b n) a j| ≤ n := by
  unfold observe projection
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_) (by simp)
  intro i _
  have hw : |pair b n j i| ≤ 1 := by
    rw [pair, window]
    split_ifs <;> first | exact cumulative_bounded hb n i | norm_num
  cases h : a i <;> simpa [sign] using hw

def summarize (hb : 0 ≤ b) (n : ℕ) (a : Fin n → Bool) : Code n :=
  fun j => ⟨_, floor_mem (pair_counts hb a j)⟩

def decode (hab : a ≤ b) (hd : δ ≤ 1) (n : ℕ) (m : Code n) :=
  closest (visible_compact δ a b) (visible_nonempty hab hd) (continuous_predictor n)
    (pair b n) fun j => ((m j).val : ℝ)

theorem decode_mem (hab : a ≤ b) (hd : δ ≤ 1) (m : Code n) :
    decode hab hd n m ∈ visible δ a b :=
  closest_mem (visible_compact δ a b) (visible_nonempty hab hd) (continuous_predictor n) _ _

def speedConst := 704 / separationConst ^ 2

theorem speedConst_pos : 0 < speedConst := by
  have := separationConst_pos
  unfold speedConst
  positivity

namespace Valid

variable (h : Valid b n) (ha : 0 ≤ a) (hab : a ≤ b) (hδ : 0 < δ) (hd : δ ≤ 1)

include h ha hδ in
theorem gap_risk (hw : w ∈ visible δ a b) :
    (experiment n w).expect (fun y =>
      speedGap n w (decode hab hd n (summarize h.nonneg n y)) ^ 2) ≤
      speedConst * speedNoise δ b n ^ 2 := by
  have he := closest_risk (visible_compact δ a b) (visible_nonempty hab hd)
    (continuous_predictor n) (mul_pos h.sensitivity_pos (half_pos hδ)) hw
    (G := speedGap n) (fun v _ => h.speedGap_nonneg w v)
    (fun _ hv => h.separates_speed ha hw hv)
    (B := fun y j => (((summarize h.nonneg n y j).val : ℤ) : ℝ))
    (fun _ _ => floor_error _)
  refine he.trans ?_
  have ht : (∑ j, strength (pair b n j)) ≤ 20 * info b n := by
    rw [Fintype.sum_bool]
    linarith only [h.pair_upper true, h.pair_upper false]
  rw [Fintype.card_bool, Nat.cast_ofNat]
  have hp := h.hp
  have hi := h.ip
  have hc := separationConst_pos
  unfold speedConst speedNoise sensitivity
  rw [div_pow (load _ _), mul_pow δ, Real.sq_sqrt hi.le]
  field_simp
  linarith only [ht, h.info_one]

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
