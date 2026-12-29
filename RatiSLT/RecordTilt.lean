/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordSuppression
import RatiSLT.PanelWeights

/-! # One individual gives a normalized tilt

The upper bound is on information per individual. Empty
records need no restriction at all on their mismatch.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {L s₀ : ℝ}
variable {t : ℝ}

def recordFamily (m : ℕ) (d : ℝ) : LawFamily Population (Row m) where
  law := (records m d).population
  measurable y := (continuous_record m d y).measurable

theorem recordFamily_high (m : ℕ) (d : ℝ) :
    (recordFamily m d).law (point high) = (choice d).iid m := by
  change (records m d).population (point high) = _
  rw [records_point, show high.val = 1 from rfl, mul_one]

private theorem recordWeight_bound (t d : ℝ) (m : ℕ) (φ : ℝ → ℝ)
    (hp : ∀ y, 0 ≤ φ (signWeight t d y))
    (he : (choice d).expect (fun y => φ (signWeight t d y)) ≤ exp (8 * t ^ 2 * d ^ 2)) :
    ((choice d).iid m).expect (fun y => ∏ i, φ (signWeight t d (y i))) ≤
      exp (8 * t ^ 2 * info m d) := by
  rw [ProbDist.iid_factor _ _ (fun _ y => φ (signWeight t d y)), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin,
    show 8 * t ^ 2 * info m d = (m : ℝ) * (8 * t ^ 2 * d ^ 2) by unfold info; ring,
    exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun y _ =>
    mul_nonneg ((choice d).nonneg y) (hp y)) he m

theorem record_tilt (hL : 1 ≤ L) (hi : info m d ≤ L ^ 2)
    (ht : 0 ≤ t) (hu : t * L ^ 2 ≤ 1 / 4) :
    Tilt (recordFamily m d) (point high) meanGap (t * (cosh L ^ 2)⁻¹ * info m d / 2)
      (exp (8 * t ^ 2 * info m d)) (recordWeight m t d) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have he : recordWeight 0 t d = fun _ => 1 := by funext y; simp [recordWeight]
    rw [he]
    constructor <;> simp [info, ProbDist.expect_const]
  have hd : |d| ≤ L := le_of_sq_le_sq (by
    rw [sq_abs]
    exact (le_mul_of_one_le_left (sq_nonneg d)
      (by exact_mod_cast hm : (1 : ℝ) ≤ (m : ℝ))).trans hi) (zero_le_one.trans hL)
  have ha := (mul_le_mul_of_nonneg_left
    (hd.trans (le_self_pow₀ hL (by decide : 2 ≠ 0))) ht).trans hu
  have hb := (mul_le_mul_of_nonneg_left hi ht).trans hu
  refine ⟨fun y => Finset.prod_pos fun j _ => signWeight_pos ht ha _,
    ?_, ?_, ?_, population_suppress ht hd ha (by linarith only [hb])⟩
  · rw [recordFamily_high]
    unfold recordWeight
    rw [ProbDist.iid_factor _ _ (fun _ => signWeight t d)]
    simp
  · rw [recordFamily_high]
    simpa only [recordWeight, Finset.prod_pow] using recordWeight_bound t d m
      (fun z => z ^ 2) (fun _ => sq_nonneg _) (signWeight_second ht d)
  · rw [recordFamily_high]
    simpa only [recordWeight, Finset.prod_inv_distrib] using recordWeight_bound t d m
      (fun z => z⁻¹) (fun y => inv_nonneg.mpr (signWeight_pos ht ha y).le)
      (signWeight_inverse ht ha)

end Rati.SLT.DiscountProbe.FreshPanel
