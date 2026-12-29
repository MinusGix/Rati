/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AlarmScore

/-! # A low action requires exponentially large evidence

Except on panels with an unusually large individual score
or an atypical sum of squares, the log likelihood at the
oracle is at least half the squared Fisher distance less
a universal constant. The argument includes all ties.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology
open LikelihoodOrder

variable {I : Type*} [Fintype I] {r : I → ℝ} {s t z w J R Q F ε : ℝ}
    {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ} {B U : ℝ} {f : A → Bool}

theorem alarm_numeric (he : ε ∈ Icc (0 : ℝ) 1) (hF : ε * F ≤ 1) (hQ : |Q - F| ≤ 1)
    (hz : Q ≤ (1 + ε) * z + 2 * ε + 1) :
    F / 2 - 14 ≤ z - (1 / 2 + 4 * ε) * Q := by
  obtain ⟨ha, hb⟩ := abs_le.mp hQ
  have hh : ε * Q ≤ 2 := by
    linarith only [hF, he.2, mul_le_mul_of_nonneg_left hb he.1]
  have ht : Q - 5 ≤ z := by
    apply (mul_le_mul_iff_right₀ (show 0 < 1 + ε by linarith only [he.1])).mp
    linarith only [hh, hz, he.1]
  linarith only [ha, hh, ht]

theorem alarm_evidence (hr : ∀ i, -1 < r i) (hR : 0 ≤ R) (hb : ∀ i, |r i| ≤ R)
    (hw : w ∈ Ioc (0 : ℝ) (1 / 2)) (he : w * R ≤ 1) (hf : w * R * (w ^ 2 * J) ≤ 1)
    (hq : |w ^ 2 * (observedInfo r - J)| ≤ 1)
    (hm : (∫ s in (0 : ℝ)..1, (w - s) * exp (sampleLog r s)) ≤ 0) :
    w ^ 2 * J / 2 - 14 ≤ sampleLog r w := by
  rw [mul_sub] at hq
  have hh := alarm_constraint hr hR (fun i => (le_abs_self _).trans (hb i)) hw.1 hm
  rw [mul_assoc 2] at hh
  refine (alarm_numeric ⟨mul_nonneg hw.1.le hR, he⟩ hf hq hh).trans ?_
  rw [← mul_assoc 4]
  exact sampleLog_lower hr hb ⟨hw.1.le, hw.2⟩

theorem Optimal.low_integral (h : Optimal P f B U w) (hc : ∀ i, Continuous fun s => P s i)
    (hb : 0 < B) (hu : 0 ≤ U) {i : A} (hi : f i = false)
    (hp : 0 < P 0 i) (hl : ∀ s, P s i / P 0 i = exp (sampleLog r s.val)) :
    (∫ s in (0 : ℝ)..1, (w - s) * exp (sampleLog r s)) ≤ 0 := by
  have he := (h.gain_sign hc i).1 hi
  unfold gain at he
  have ht := (mul_le_mul_iff_right₀ hb).mp ((le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hu)) hp.le)).trans
      (he.trans_eq (mul_zero B).symm))
  rw [integral_unit] at ht
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← intervalIntegral.integral_mul_const, zero_mul]
  refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) ht
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  simp only [projIcc_of_mem _ hs, mul_assoc]
  rw [← show P ⟨s, hs⟩ i / P 0 i = exp (sampleLog r s) from hl ⟨s, hs⟩,
    div_mul_cancel₀ _ hp.ne']

end Rati.SLT.Switch
