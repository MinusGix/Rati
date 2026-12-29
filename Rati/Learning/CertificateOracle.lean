/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateBinary

/-!
# When does a finite sample replace knowledge of the false row?

For a two-label instrument there is a sharp transition.
Uniqueness of the coin estimator fixes what a rule must do
on both constant negative samples. The least favorable mixed
row has a label of minimum positive probability.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
open Set Real Filter Topology ProbDist CountSimulation

open CoinRisk
variable {m n : ℕ} {d : ℝ}

def Feasible (d : ℝ) (m n : ℕ) (r : ℝ) :=
  ∃ f : Word m → Word n → ℝ,
    ∀ K, Floor (K false) d → sampleLoss K f ≤ r

theorem forced {f : Word m → Word n → ℝ} (hd : d ≤ 1) (hn : 0 < n)
    (h : ∀ K, Floor (K false) d → sampleLoss K f ≤ price n) (b : Bool) :
    (fun w => f (fixed b m) (bit b (!b) ∘ w)) = rule := by
  have hb : b ≠ !b := by cases b <;> decide
  apply (CoinRisk.unique hn _).mp
  intro Q
  have hh := h _ (experiment_floor b (!b) Q hd)
  have hf : experiment b (!b) Q false = dirac b := by
    ext i
    by_cases he : i = b <;> simp [experiment,he]
  have ht : experiment b (!b) Q true = Q.map (bit b (!b)) := by
    ext i
    cases i <;> cases b <;> simp [experiment,map_apply,bit]
  rw [sampleLoss,experiment_cert hb,hf,ht,point,expect_dirac,← iid_map,expect_map] at hh
  exact hh

theorem required (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hm : 0 < m) (hn : 0 < n)
    (h : Feasible d m n (price n)) :
    (1-d)^m*(1-low n)^2 + d^m*low n^2 ≤ price n := by
  obtain ⟨f,hf⟩ := h
  have hu : d ∈ Icc (0:ℝ) 1 := ⟨hd.1.le,by linarith only [hd.2]⟩
  let K := pair false true hu
  have h₀ : f (fixed false m) (fixed true n) = 1-low n :=
    (congrFun (forced hu.2 hn hf false) (fixed true n)).trans (right_value hn)
  have h₁ : f (fixed true m) (fixed true n) = low n :=
    (congrFun (forced hu.2 hn hf true) (fixed false n)).trans (left_value hn)
  have hk := hf K (pair_floor (by decide : false ≠ true) hu
    (by linarith only [hd.2]) (Or.inr le_rfl))
  have he : certified K true = 0 :=
    (pair_cert (by decide : false ≠ true) hu).trans (ite_eq_right hd.1.ne')
  have ht : K true = dirac true := by ext i; cases i <;> simp [K,pair]
  rw [sampleLoss,he,ht,point] at hk
  simp only [expect_dirac,sub_zero] at hk
  have hg (w : Word m) : use rule w (fixed true n) ^ 2 ≤ f w (fixed true n)^2 := by
    by_cases h : w = fixed false m
    · simp only [use,h,ite_true,h₀]
      rw [show rule (fixed true n) = 1-low n from right_value hn]
    by_cases h' : w = fixed true m
    · rw [use,ite_eq_right h,ite_eq_left h',h',h₁]
      rw [show rule (flipWord (fixed true n)) = low n from left_value hn]
    simp [use,h,h',sq_nonneg]
  have hh := (((K false).iid m).expect_mono hg).trans hk
  rw [contributions hm,show K false false = 1-d by simp [K,pair],
    show K false true = d by simp [K,pair],
    show rule (fixed true n) = 1-low n from right_value hn,
    show rule (flipWord (fixed true n)) = low n from left_value hn] at hh
  exact hh

theorem oracle_iff (hd : d ∈ Ioc (0 : ℝ) (1 / 2)) (hm : 0 < m) (hn : 0 < n) :
    Feasible d m n (price n) ↔
      (1-d)^m * (1+2*√n)^2 + d^m ≤ 1 := by
  have hp : 0 < low n := by unfold low; positivity
  have he : 1-low n = (1+2*√n)*low n := by
    unfold low
    field_simp
    ring
  have hc : (1-d)^m * (1+2*√n)^2 + d^m ≤ 1 ↔
      (1-d)^m*(1-low n)^2 + d^m*low n^2 ≤ price n := by
    rw [he,mul_pow,price_eq,← mul_assoc,← add_mul,
      mul_le_iff_le_one_left (sq_pos_of_pos hp)]
  rw [hc]
  refine ⟨required hd hm hn,fun h => ⟨use rule,fun K hK =>
    bound hm hK (fun Q => (equalizer Q hn).le) (fun p hp v => ?_)⟩⟩
  rw [show rule (flipWord v) = 1 - rule v from flip hn v]
  exact (endpoint_bound m hd.1.le hp (values hn v)).trans h

end Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
