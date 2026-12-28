/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ContrastFit
import RatiSLTExamples.JointSeparation
import RatiSLTExamples.HistoryBayes

/-!
# One decoder for signal and speed

The same integer messages as for the reward estimate serve for
simultaneous estimation. Minimize the residual over any compact
subdomain in the original parameter rectangle.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning BinaryRegression Contrast Set Filter
open scoped Topology

theorem continuous_predictor (n : ℕ) : Continuous (predictor n) := by
  refine continuous_pi fun i => ?_
  have hn : (0 : ℝ) < ↑(i.val + 1) := by positivity
  exact ((Real.continuous_const_rpow hn.ne').comp continuous_snd.neg).mul continuous_fst

theorem domain_nonempty : domain.Nonempty := ⟨(0,0), by norm_num [domain]⟩

variable {n : ℕ} {S : Set (ℝ × ℝ)} {w : ℝ × ℝ}
  (hc : IsCompact S) (he : S.Nonempty)

def fitOn (n : ℕ) (a : Code n) :=
  closest hc he (continuous_predictor n) (weights n) fun j => ((a j).val : ℝ)

def jointDecode := fitOn compact_domain domain_nonempty

def jointEstimate (n : ℕ) := jointDecode n ∘ pack n

theorem fitOn_mem (a : Code n) : fitOn hc he n a ∈ S :=
  closest_mem hc he (continuous_predictor n) _ _

theorem jointEstimate_mem (a : Fin n → Bool) : jointEstimate n a ∈ domain :=
  fitOn_mem compact_domain domain_nonempty (pack n a)

theorem jointGap_nonneg (n : ℕ) (w v : ℝ × ℝ) : 0 ≤ jointGap n w v :=
  (abs_nonneg _).trans (le_max_left _ _)

def jointConst := 9216 / curvature ^ 2

theorem jointConst_pos : 0 < jointConst := by
  unfold jointConst
  have := curvature_pos
  positivity

theorem fitOn_error (hS : S ⊆ domain) (hn : 1 ≤ n) (hl : 4 ≤ logSize n)
    (hw : w ∈ S) (a : Fin n → Bool) :
    jointGap n w (fitOn hc he n (pack n a)) ^ 2 ≤
      128 * ((∑ j, projection (predictor n w) (weights n j) a ^ 2) + 2) / slope n ^ 2 := by
  have ht := closest_error hc he (continuous_predictor n)
    (div_pos (slope_pos hl) (by norm_num : (0 : ℝ) < 4)) hw
    (G := jointGap n) (fun _ _ => jointGap_nonneg _ _ _)
    (fun v hv => joint_separation hn hl (hS hw) (hS hv)) a (b := fun j => (encode n a j : ℝ))
    (encode_bound hn a)
  rw [Fintype.card_bool, Nat.cast_ofNat] at ht
  refine ht.trans_eq ?_
  ring

theorem fitOn_risk (hS : S ⊆ domain) (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hw : w ∈ S) :
    (experiment n w).expect (fun a => jointGap n w (fitOn hc he n (pack n a)) ^ 2) ≤
      jointConst / logSize n := by
  have ht := closest_risk hc he (continuous_predictor n)
    (div_pos (slope_pos hl) (by norm_num : (0 : ℝ) < 4)) hw
    (G := jointGap n) (fun _ _ => jointGap_nonneg _ _ _)
    (fun v hv => joint_separation hn hl (hS hw) (hS hv))
    (B := fun a j => (encode n a j : ℝ)) (encode_bound hn)
  rw [Fintype.card_bool, Nat.cast_ofNat] at ht
  have hs : (∑ j, strength (weights n j)) ≤ 1 + logSize n :=
    (total_strength n).trans (harmonic_upper n)
  refine ht.trans ?_
  have hp : 0 < logSize n := by linarith
  have hk := curvature_pos
  unfold slope jointConst
  field_simp
  linarith only [hs, hl]

theorem joint_risk (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hw : w ∈ domain) :
    (experiment n w).expect (fun a => jointGap n w (jointEstimate n a) ^ 2) ≤
      jointConst / logSize n :=
  fitOn_risk compact_domain domain_nonempty (Subset.rfl) hn hl hw

end Rati.SLT.DiscountProbe.Ages
