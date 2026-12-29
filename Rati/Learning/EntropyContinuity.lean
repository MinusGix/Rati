/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SmoothedPosterior
import Rati.Learning.QaryFano

/-! # A sharp continuity bound for conditional entropy

Control total variation of the joint laws and fix only the number
of hidden states. The observation alphabet and both priors are
arbitrary. Clipping the radius at chance error gives a continuous
bound at all nonnegative radii, including for one hidden state.
-/

noncomputable section
namespace Rati.Learning.Channel
open Real (log)

variable {Θ X Y Z A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {G : Channel Y Z ℝ}
  {p q : ProbDist Y ℝ} {π : ProbDist Θ ℝ}
open Set
variable {ρ : ProbDist Θ ℝ} {ε : ℝ} {H : Channel Θ Y ℝ}
open Qary
open Real (qaryEntropy)

def infoModulus (d : ℕ) (ε : ℝ) := qaryEntropy d (min ε (chance d))

theorem infoModulus_continuous (d : ℕ) : Continuous (infoModulus d) :=
  Real.qaryEntropy_continuous.comp (continuous_id.min continuous_const)

theorem infoModulus_zero {d : ℕ} (hd : 0 < d) : infoModulus d 0 = 0 := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hc : 0 ≤ chance d := sub_nonneg.mpr
    ((one_div_le_one_div_of_le zero_lt_one h).trans_eq (by norm_num))
  rw [infoModulus, min_eq_left hc, Real.qaryEntropy_zero]

theorem infoModulus_nonneg {d : ℕ} (hd : 0 < d) (he : 0 ≤ ε) : 0 ≤ infoModulus d ε := by
  by_cases hm : 2 ≤ d
  · exact Real.qaryEntropy_nonneg (le_min he (chance_mem hm).1)
      ((min_le_right _ _).trans (chance_mem hm).2)
  have hd1 : d = 1 := by omega
  simp [hd1, infoModulus, chance, min_eq_right he]

theorem chance_pos {d : ℕ} (m : 2 ≤ d) : 0 < chance d := by
  have h : (1 : ℝ) < d := by exact_mod_cast (show 1 < d from m)
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (d : ℝ))).mpr (by linarith))

theorem smoothing_cost {d : ℕ} (m : 2 ≤ d) (he : 0 < ε) :
    let r := min ε (chance d)
    (log (1 - r) - log (r / (d - 1 : ℝ))) * ε - log (1 - r) = infoModulus d ε := by
  intro r
  have hd : (1 : ℝ) < d := by exact_mod_cast (show 1 < d from m)
  have hp : 0 < r := lt_min he (chance_pos m)
  have heq : (log (1 - r) - log (r / (d - 1 : ℝ))) * ε =
      (log (1 - r) - log (r / (d - 1 : ℝ))) * r := by
    rcases le_total ε (chance d) with h|h
    · rw [show r = ε from min_eq_left h]
    have hx : r / (d - 1 : ℝ) = 1 - r := by
      rw [show r = chance d from min_eq_right h, chance]
      field_simp
      ring
    rw [hx, sub_self, zero_mul, zero_mul]
  rw [heq, Real.log_div hp.ne' (sub_pos.mpr hd).ne']
  change _ = qaryEntropy d r
  rw [Real.qaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Real.negMulLog]
  ring

theorem condEntropy_le_of_joint_eq (h : K.joint π = H.joint ρ) :
    condEntropy π K ≤ condEntropy ρ H := by
  have hc : CoversPosterior π K (H.reversal ρ) := by
    intro θ y hθ
    apply covers_reversal ρ H
    change H.joint ρ (θ, y) ≠ 0
    rwa [← h]
  have hs := logScore_bayes _ _ hc
  rw [logScore_expect, h, ← logScore_expect, reversal_logScore] at hs
  exact neg_le_neg_iff.mp hs

theorem condEntropy_sub_le (m : 2 ≤ Fintype.card Θ)
    (h : tvDist (K.joint π) (H.joint ρ) ≤ ε) :
    condEntropy π K - condEntropy ρ H ≤ infoModulus (Fintype.card Θ) ε := by
  rcases ((tvDist_nonneg _ _).trans h).eq_or_lt with he|he
  · rw [← he, infoModulus_zero (by omega)]
    exact sub_nonpos.mpr (condEntropy_le_of_joint_eq
      ((tvDist_eq_zero_iff _ _).mp (h.trans_eq he.symm |>.antisymm (tvDist_nonneg _ _))))
  let r := min ε (chance (Fintype.card Θ))
  have hr : 0 < r := lt_min he (chance_pos m)
  have hm : r ∈ Icc 0 (chance (Fintype.card Θ)) := ⟨hr.le, min_le_right _ _⟩
  have hd : (1 : ℝ) < Fintype.card Θ := by exact_mod_cast (show 1 < Fintype.card Θ from m)
  let a := r / (Fintype.card Θ - 1 : ℝ)
  have ha : 0 < a := div_pos hr (sub_pos.mpr hd)
  let D : Channel Y Θ ℝ := ⟨fun y => smooth (H.reversal ρ y) m hm⟩
  have hb (y : Y) (θ : Θ) : D y θ ∈ Icc a (1 - r) := (smooth_bounds m hm _ θ).1
  have hc : CoversPosterior π K D := fun θ y _ => (ha.trans_le (hb y θ).1).ne'
  have h₁ := logScore_bayes K π hc
  have h₂ := logScore_lower H ρ (D := D) (smoothing_bounds m hm).2.2
    (fun y θ => (smooth_bounds m hm (H.reversal ρ y) θ).2)
  have hn := Real.log_le_log ha (smoothing_bounds m hm).2.1
  have hs := (logScore_stability K H π ρ ha hb).trans
    (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hn))
  have hi : (log (1 - r) - log a) * ε - log (1 - r) =
      infoModulus (Fintype.card Θ) ε := smoothing_cost m he
  linarith only [hi, h₁, h₂, (abs_le.mp hs).1]

theorem condEntropy_continuity [Nonempty Θ]
    (h : tvDist (K.joint π) (H.joint ρ) ≤ ε) :
    |condEntropy π K - condEntropy ρ H| ≤ infoModulus (Fintype.card Θ) ε := by
  by_cases hm : 2 ≤ Fintype.card Θ
  · have hr : tvDist (H.joint ρ) (K.joint π) ≤ ε := by rwa [tvDist_symm]
    exact abs_sub_le_iff.mpr ⟨condEntropy_sub_le hm h, condEntropy_sub_le hm hr⟩
  have hp := Fintype.card_pos (α := Θ)
  have he : Fintype.card Θ = 1 := by omega
  have hu (p : ProbDist Θ ℝ) (F : Channel Θ Y ℝ) : condEntropy p F = 0 := by
    have ha := entropy_le_log_card p
    rw [he, Nat.cast_one, Real.log_one] at ha
    exact ((sub_nonneg.mp (mutualInfo_nonneg p F)).trans ha).antisymm
      (condEntropy_nonneg p F)
  rw [hu, hu, sub_self, abs_zero]
  exact infoModulus_nonneg hp ((tvDist_nonneg _ _).trans h)

theorem info_continuity [Nonempty Θ] (h : tvDist (K.joint π) (H.joint π) ≤ ε) :
    |mutualInfo π K - mutualInfo π H| ≤ infoModulus (Fintype.card Θ) ε := by
  rw [mutualInfo, mutualInfo, sub_sub_sub_cancel_left, abs_sub_comm]
  exact condEntropy_continuity h

theorem info_continuity_rows [Nonempty Θ] (π : ProbDist Θ ℝ)
    (h : ∀ θ, tvDist (K θ) (H θ) ≤ ε) :
    |mutualInfo π K - mutualInfo π H| ≤ infoModulus (Fintype.card Θ) ε := by
  apply info_continuity
  rw [tvDist_joint_rows]
  exact (π.expect_mono h).trans_eq (π.expect_const ε)

theorem infoModulus_binary (h : ε ≤ 1 / 2) :
    infoModulus 2 ε = Real.binEntropy ε := by
  have he : chance 2 = 1 / 2 := by norm_num [chance]
  rw [infoModulus, he, min_eq_left h, Real.qaryEntropy_two]

end Rati.Learning.Channel
