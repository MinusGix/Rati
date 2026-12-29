/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateUniform

/-!
# A third label can raise the leading error by one third

The ratio of the two formulas is largest when the chance
of missing a possible label is the ordinary coin variance
bound 1/(4n). This ratio is attained in the limit.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {d s : ℝ} {k m n : ℕ}

theorem peak_ratio (hs : s ∈ Ico (0 : ℝ) (1 / 2)) :
    max s (1/4) ≤ peak s ∧ peak s ≤ 4/3 * max s (1/4) := by
  have hp : 0 < 4*(1-s) := by linarith only [hs.2]
  unfold peak
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  rcases le_total s (1/4) with h|h
  · rw [max_eq_right h]
    constructor <;> linarith only [h,hs.1]
  rw [max_eq_left h]
  constructor
  · linarith only [sq_nonneg (2*s-1)]
  linarith only [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 3/4-s by linarith only [hs.2])]

theorem contrast (hk : 3 ≤ k) (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hn : 0 < n) (m : ℕ) :
    formula 2 d m n ≤ formula k d m n ∧
      formula k d m n ≤ 4/3 * formula 2 d m n := by
  unfold formula
  dsimp only
  by_cases h : (n:ℝ)*(1-d)^m < 1/2
  · simp only [h,ite_true,ite_eq_right (by omega : k ≠ 2)]
    have hp : 0 < (n:ℝ) := by positivity
    have h₀ := mul_nonneg hp.le (pow_nonneg (show 0 ≤ 1-d by linarith only [hd.2]) m)
    have hh := peak_ratio ⟨h₀,h⟩
    have he : (n:ℝ) * max ((1-d)^m) (1/(4*n)) = max (n*(1-d)^m) (1/4) := by
      rw [mul_max_of_nonneg _ _ hp.le]
      congr 1
      field_simp
    rw [le_div_iff₀' hp,div_le_iff₀' hp,he,mul_left_comm,he]
    exact hh
  simp only [ite_eq_right h,le_refl,true_and]
  exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

theorem at_quarter (hk : 3 ≤ k) (hn : 0 < n) (hs : n * (1 - d) ^ m = 1 / 4) :
    formula k d m n = 4/3 * formula 2 d m n := by
  have hp : 0 < (n:ℝ) := by positivity
  have he : (1-d)^m = 1/(4*n) := by
    rw [eq_div_iff (by positivity)]
    linarith only [hs]
  simp only [formula,hs,ite_eq_left (by norm_num : (1:ℝ)/4 < 1/2),ite_true,
    ite_eq_right (by omega : k ≠ 2),peak]
  rw [he,max_self]
  field_simp
  ring

theorem sharp_contrast :
    Tendsto (fun j : ℕ => minimax (Fin 3) (1/2) (j+2) (2^j) /
      minimax Bool (1/2) (j+2) (2^j)) atTop (𝓝 (4/3)) := by
  have hd : ∀ _ : ℕ, (1:ℝ)/2 ∈ Ioc (0:ℝ) (1/2) := by norm_num
  have hn : Tendsto (fun j : ℕ => 2^j : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ha := uniform (fun _ => Fin 3) _ (fun j => j+2) _ hd hn
  have hb := uniform (fun _ => Bool) _ (fun j => j+2) _ hd hn
  simp only [Fintype.card_fin,Fintype.card_bool] at ha hb
  have ht := (ha.div hb (by norm_num)).mul_const (4/3)
  rw [div_one,one_mul] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  have hp : 0 < (2:ℕ)^j := by positivity
  have he : ((2:ℕ)^j:ℝ) * (1-1/2)^(j+2) = 1/4 := by
    rw [show (1-1/2:ℝ) = 1/2 by norm_num,pow_add,div_pow]
    push_cast
    field_simp
    norm_num
  have h₀ := (price_bound (hd j) hp (formula_upper Bool (hd j) hp (j+2))).1
  rw [Fintype.card_bool] at h₀
  simp only [Pi.div_apply]
  rw [← Nat.cast_pow] at he
  rw [at_quarter (m:=j+2) (d:=1/2) (le_refl 3) hp he]
  rw [div_div_div_comm]
  field_simp

end Rati.Learning.SampleConversion.BinarySource.Calibration
