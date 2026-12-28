/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCrossing
import RatiSLT.BinaryCapital

/-! # A bet against excursions in a prescribed direction

Sell a small amount of the likelihood ratio at u and buy
protection at u-v and u+v. A loss relative to one is possible
only if neither neighboring tilt dominates the central one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}

def ratio (H : ProbePlan) (u : ℝ) : Weight :=
  fun n a => H.law u n a / H.law 0 n a

theorem ratio_pos (H : ProbePlan) (u : ℝ) (a : Row n) : 0 < H.ratio u n a :=
  div_pos (H.law_pos _ _) (H.law_pos _ _)

theorem null_eq (H J : ProbePlan) (a : Row n) : H.law 0 n a = J.law 0 n a := by
  simp only [law_apply, likelihood, mul_zero]

theorem ratio_fair (H J : ProbePlan) (u : ℝ) :
    Capital (fun n a => J.law 0 n a) (H.ratio u) := by
  refine ⟨fun n a => (H.ratio_pos _ _).le, fun n a => ?_⟩
  simp only [ratio, null_eq J H, mul_div_cancel₀ _ (H.law_pos 0 _).ne']
  exact (H.coherent u).split _ _

theorem ratio_idle {a : Row n} (h : H.pick n a = 0) (u : ℝ) : Inactive (H.ratio u) n a := by
  intro b
  rw [ratio, ratio, law_follow, law_follow, h, zero_mul, zero_mul,
    mul_div_mul_right _ _ (choice_pos _ b).ne']

theorem ratio_shift (H : ProbePlan) (u v : ℝ) (a : Row n) :
    H.ratio u n a * Real.exp (H.residual u n a * (v - u) - H.info n a * (v - u) ^ 2 / 2) ≤
      H.ratio v n a := by
  rw [ratio, ratio, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (H.reweight_lower u v a) (H.law_pos 0 a).le

def bet (H : ProbePlan) (j : ℕ) (u v : ℝ) : Weight := fun n a =>
  1 - (H.ratio u n a - (H.ratio (u - v) n a + H.ratio (u + v) n a) / 4) / ((j : ℝ) + 1)

theorem bet_entry (H : ProbePlan) (j : ℕ) (u v : ℝ) (a : Row 0) :
    H.bet j u v 0 a = entry j := by
  simp only [bet, ratio, law_apply, likelihood, Finset.univ_eq_empty, Finset.prod_empty, div_one,
    entry]
  ring

theorem bet_idle {a : Row n} (h : H.pick n a = 0) (j : ℕ) (u v : ℝ) :
    Inactive (H.bet j u v) n a := by
  intro b
  simp only [bet, ratio_idle h _ b]

theorem bet_fair (H J : ProbePlan) (j : ℕ) (u v : ℝ) (hn : ∀ n a, 0 ≤ H.bet j u v n a) :
    Capital (fun n a => J.law 0 n a) (H.bet j u v) := by
  refine ⟨hn, fun n a => ?_⟩
  unfold bet
  have h0 := (J.coherent 0).split n a
  have h1 := (H.ratio_fair J u).fair n a
  have h2 := (H.ratio_fair J (u - v)).fair n a
  have h3 := (H.ratio_fair J (u + v)).fair n a
  rw [div_eq_mul_inv _ ((j : ℝ) + 1), div_eq_mul_inv _ ((j : ℝ) + 1),
    div_eq_mul_inv _ ((j : ℝ) + 1)]
  linear_combination h0 - ((j : ℝ) + 1)⁻¹ * h1 + ((j : ℝ) + 1)⁻¹ / 4 * h2 +
    ((j : ℝ) + 1)⁻¹ / 4 * h3

theorem ratio_upper (H : ProbePlan) (u : ℝ) (a : Row n) :
    H.ratio u n a ≤ Real.exp (H.residual u n a * u + H.info n a * u ^ 2 / 2) := by
  have h := H.ratio_shift u 0 a
  have he : H.ratio 0 n a = 1 := div_self (H.law_pos 0 a).ne'
  rw [he, zero_sub, neg_sq, mul_neg, ← neg_add', Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)] at h
  exact h

theorem bet_loss {a : Row n} (h : H.bet j u v n a < 1) :
    H.ratio (u - v) n a < 4 * H.ratio u n a ∧
    H.ratio (u + v) n a < 4 * H.ratio u n a := by
  unfold bet at h
  have hh : 0 < H.ratio u n a - (H.ratio (u - v) n a + H.ratio (u + v) n a) / 4 := by
    rw [← div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (j : ℝ) + 1)]
    linarith only [h]
  constructor <;> linarith only [hh, H.ratio_pos (u - v) a, H.ratio_pos (u + v) a]

theorem loss_center {a : Row n} (h : H.bet j u v n a < 1) :
    |H.residual u n a| * v ≤ Real.log 4 + H.info n a * v ^ 2 / 2 := by
  have he {z : ℝ} (hz : H.ratio z n a < 4 * H.ratio u n a) :
      H.residual u n a * (z - u) - H.info n a * (z - u) ^ 2 / 2 ≤ Real.log 4 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
    rw [mul_comm] at hz
    exact (mul_le_mul_iff_right₀ (H.ratio_pos u a)).mp ((H.ratio_shift u z a).trans hz.le)
  rcases le_total 0 (H.residual u n a) with hp | hp
  · have hu := he (bet_loss h).2
    rw [add_sub_cancel_left] at hu
    rw [abs_of_nonneg hp]
    exact sub_le_iff_le_add.mp hu
  have hl := he (bet_loss h).1
  rw [sub_right_comm, sub_self, zero_sub, mul_neg, neg_sq] at hl
  rw [abs_of_nonpos hp, neg_mul]
  exact sub_le_iff_le_add.mp hl

variable {M : ℝ}

theorem loss_residual {a : Row n} (h : H.bet j u v n a < 1) (hv : 0 < v)
    (h₁ : 1 ≤ M) (h₂ : H.info n a ≤ M + 1) (h₃ : Real.log 4 ≤ M * v ^ 2) :
    |H.residual u n a| ≤ 2 * M * v := by
  apply (mul_le_mul_iff_left₀ hv).mp
  have hi : H.info n a ≤ 2 * M := by linarith only [h₁, h₂]
  linarith only [loss_center h, h₃, mul_le_mul_of_nonneg_right hi (sq_nonneg v)]

/-- The stake is affordable throughout a block, including prefixes
where little information has accumulated. -/
theorem bet_nonneg {a : Row n} (hu : 0 ≤ u) (hv : 0 < v)
    (h₁ : 1 ≤ M) (h₂ : H.info n a ≤ M + 1) (h₃ : Real.log 4 ≤ M * v ^ 2)
    (h₄ : 2 * M * v * u + (M + 1) * u ^ 2 / 2 ≤ Real.log ((j : ℝ) + 1)) :
    0 ≤ H.bet j u v n a := by
  rcases lt_or_ge (H.bet j u v n a) 1 with h | h
  · have hs := (le_abs_self _).trans (loss_residual h hv h₁ h₂ h₃)
    have he : H.ratio u n a ≤ (j : ℝ) + 1 := by
      refine (H.ratio_upper u a).trans ?_
      rw [← Real.le_log_iff_exp_le (by positivity)]
      exact (add_le_add (mul_le_mul_of_nonneg_right hs hu)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
          zero_le_two)).trans h₄
    rw [bet, sub_nonneg, div_le_iff₀ (by positivity), one_mul]
    exact (sub_le_self _ (div_nonneg
      (add_nonneg (H.ratio_pos _ _).le (H.ratio_pos _ _).le) (by norm_num))).trans he
  exact zero_le_one.trans h

end Rati.SLT.DiscountProbe.ProbePlan
