/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalLogTail
import RatiSLT.LocalTest

/-! # Fourth moments control the tails of the candidate rule

A mistake at distance |t| costs at most twice that distance.
Its probability decays as the inverse fourth power.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

theorem tail_charge (hm : 0 < m) (hb : |b| ≤ |t|)
    (hu : |u - (m ^ 2 / 2 + m * t)| ≤ m * |t| / 2) (x : ℝ) :
    m ^ 4 * (hingeLoss b t (scoreStep (x - m ^ 2 / 2) 0) * |t| ^ 3) ≤
      32 * (x - u) ^ 4 := by
  let L := hingeLoss b t (scoreStep (x - m ^ 2 / 2) 0)
  have hl : L ≤ 2 * |t| := by
    unfold L hingeLoss scoreStep
    have hx := abs_le.mp hb
    have ht := abs_le.mp (le_refl |t|)
    split_ifs <;> cases max_choice (t + b) 0 <;> simp_all only [mul_one, mul_zero] <;> linarith
  by_cases hz : L ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg hz (by positivity))).trans (by positivity)
  have h : m * |t| / 2 ≤ |x - u| := by
    unfold L hingeLoss scoreStep at hz
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht] at hb hu ⊢
      rw [max_eq_left (show 0 ≤ t + b by linarith [(abs_le.mp hb).1])] at hz
      split at hz
      · simp at hz
      exact le_trans (by linarith [(abs_le.mp hu).1]) (neg_le_abs _)
    rw [abs_of_nonpos ht] at hb hu ⊢
    rw [max_eq_right (show t + b ≤ 0 by linarith [(abs_le.mp hb).2])] at hz
    split at hz
    · exact le_trans (by linarith [(abs_le.mp hu).2]) (le_abs_self _)
    simp at hz
  have hh := pow_le_pow_left₀ (by positivity) h 4
  rw [Even.pow_abs (by decide : Even 4)] at hh
  change m ^ 4 * (L * |t| ^ 3) ≤ _
  linarith only [hh, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ |t| ^ 3)) (by positivity : 0 ≤ m ^ 4)]

theorem ScoreWindow.outer (h : ScoreWindow P Z K G m M) (hg : 6 * K * m ^ 2 ≤ G)
    (he : m = G * w + b) (hb : |b| ≤ M) (ht : t ∈ Icc (-m) (G - m)) (ha : M ≤ |t|) :
    windowRisk P (localTest P G m) G w m t * |t| ^ 3 ≤ 32 * (K + 3 * K ^ 2) := by
  have hv : m + t ∈ Icc 0 G := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hm := h.radius.trans_le h.center
  let v := localFraction G (m + t)
  have hx := (P v).expect_mono fun y =>
    tail_charge hm (hb.trans ha) (h.mean_log hg hv (h.width.trans ha)) (localEvidence P G m y)
  rw [ProbDist.expect_const_mul, ProbDist.expect_mul_const, ProbDist.expect_const_mul,
    show (fun y => hingeLoss b t (scoreStep (localEvidence P G m y - m ^ 2 / 2) 0)) =
      fun y => max (t + b) 0 - (t + b) * scoreStep (localEvidence P G m y - m ^ 2 / 2) 0 from rfl,
    ProbDist.expect_sub, ProbDist.expect_const, ProbDist.expect_const_mul] at hx
  rw [windowRisk_hinge _ _ h.scale he hv, localTest, evidenceTest_miss, hingeLoss]
  apply (mul_le_mul_iff_right₀ (pow_pos hm 4)).mp
  refine hx.trans ((mul_le_mul_of_nonneg_left (h.fourth_log v)
    (by norm_num : (0 : ℝ) ≤ 32)).trans_eq ?_)
  ring

end Rati.SLT.Switch
