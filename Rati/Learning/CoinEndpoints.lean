/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinMinimax

/-!
# How large can the two endpoint errors be?

Complementing every bit complements the optimal estimate.
This bounds the combined error at two label frequencies which
must each lie between d and one minus d.
-/

noncomputable section
namespace Rati.Learning.CoinRisk
open Set Real Filter Topology ProbDist CountSimulation

variable {m n : ℕ} {d p z : ℝ}

def low (n : ℕ) := 1 / (2*(1+√n))

theorem price_eq (n : ℕ) : price n = low n ^ 2 := by
  unfold price low
  rw [div_pow,mul_pow]
  norm_num

theorem low_mem (n : ℕ) : low n ∈ Icc (0:ℝ) (1/2) := by
  unfold low
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num)
    (by linarith only [Real.sqrt_nonneg n])⟩

theorem flip (hn : 0 < n) (w : Word n) :
    rule (fun i => !w i) = 1 - rule w := by
  have he (i) : hit (!w i) = 1-hit (w i) := by cases w i <;> simp [hit]
  have e : count (fun i => !w i) = n - count w := by
    simp [count,he,Finset.sum_sub_distrib]
  unfold rule smooth
  rw [e]
  field_simp
  ring

theorem left_value (hn : 0 < n) :
    rule (fun _ : Fin n => false) = low n := by
  have he : count (fun _ : Fin n => false) = 0 := by simp [count,hit]
  unfold rule smooth low
  rw [he]
  field_simp
  linarith only [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]

theorem right_value (hn : 0 < n) :
    rule (fun _ : Fin n => true) = 1-low n := by
  exact (flip hn (fun _ => false)).trans (by rw [left_value hn])

theorem values (hn : 0 < n) (w : Word n) : rule w ∈ Icc (low n) (1-low n) := by
  have hl (u : Word n) : low n ≤ rule u := by
    rw [← left_value hn]
    unfold rule smooth
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [count_eq u,show count (fun _ : Fin n => false) = 0 by simp [count,hit]]
    exact add_le_add_left (Nat.cast_nonneg _) _
  have h := hl (fun i => !w i)
  rw [flip hn] at h
  exact ⟨hl w,by linarith⟩

theorem power_bound (m : ℕ) (hd : 0 ≤ d) (hp : p ∈ Icc d (1 - d)) :
    p^m + (1-p)^m ≤ (1-d)^m + d^m := by
  have hd' := hd.trans (hp.1.trans hp.2)
  rw [← segment_eq_Icc (hp.1.trans hp.2)] at hp
  obtain ⟨a,b,ha,hb,h,rfl⟩ := hp
  have h₁ := (convexOn_pow (𝕜:=ℝ) m).2 (show d ∈ Ici (0:ℝ) from hd)
    (show 1-d ∈ Ici (0:ℝ) from hd') ha hb h
  have h₂ := (convexOn_pow (𝕜:=ℝ) m).2 (show d ∈ Ici (0:ℝ) from hd)
    (show 1-d ∈ Ici (0:ℝ) from hd') hb ha (by rwa [add_comm])
  simp only [smul_eq_mul] at *
  rw [show 1-(a*d+b*(1-d)) = b*d+a*(1-d) by linarith only [h]]
  linarith only [h₁,h₂,congrArg (fun r : ℝ => r*(d^m+(1-d)^m)) h]

theorem endpoint_bound (m : ℕ) (hd : 0 ≤ d) (hp : p ∈ Icc d (1 - d))
    (hz : z ∈ Icc (low n) (1 - low n)) :
    p^m*z^2 + (1-p)^m*(1-z)^2 ≤ (1-d)^m*(1-low n)^2 + d^m*low n^2 := by
  have hl := (low_mem n).1
  have h₁ := pow_le_pow_left₀ (hd.trans hp.1) hp.2 m
  have h₂ := pow_le_pow_left₀ (show 0 ≤ 1-p by linarith only [hp.2,hd])
    (sub_le_sub_left hp.1 1) m
  have h₃ := mul_le_mul_of_nonneg_left (power_bound m hd hp) (sq_nonneg (low n))
  have h₄ : 0 ≤ z^2-low n^2 := sub_nonneg.mpr (pow_le_pow_left₀ hl hz.1 2)
  have h₅ : 0 ≤ (1-z)^2-low n^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hl (by linarith only [hz.2]) 2)
  have h₆ := mul_nonneg (pow_nonneg (show 0 ≤ 1-d by linarith only [hp.1,hp.2,hd]) m)
    (mul_nonneg (sub_nonneg.mpr hz.1) (sub_nonneg.mpr hz.2))
  linarith only [h₃,h₆,mul_le_mul_of_nonneg_right h₁ h₄,mul_le_mul_of_nonneg_right h₂ h₅]

end Rati.Learning.CoinRisk
