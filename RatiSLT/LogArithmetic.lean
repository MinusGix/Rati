/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogRate

/-!
# Algebra of positive random scales

Model weights, evidence and losses can depend on the same record.
Only their separate log moment estimates enter these rules.
-/

noncomputable section
namespace Rati.SLT.HasLogRate

open Rati.Learning Filter

variable {I : ℕ → Type*} [∀ n, Fintype (I n)]
  {p : ∀ n, ProbDist (I n) ℝ} {Y Z W : ∀ n, I n → ℝ} {r s : ℕ → ℝ}

theorem deterministic (hr : ∀ᶠ n in atTop, 0 < r n) :
    HasLogRate p (fun n _ => r n) r := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hr] with n hn
  exact ⟨hn,fun _ => hn,by simp [ProbDist.expect_const]⟩

theorem constant {c : ℝ} (hc : 0 < c) :
    HasLogRate p (fun _ _ => c) (fun _ => 1) := by
  refine ⟨|Real.log c| + 1,by positivity,Eventually.of_forall fun n =>
    ⟨zero_lt_one,fun _ => hc,?_⟩⟩
  simp [ProbDist.expect_const]

theorem mul (hy : HasLogRate p Y r) (hz : HasLogRate p Z s) :
    HasLogRate p (fun n a => Y n a * Z n a) (fun n => r n * s n) := by
  obtain ⟨A,hA,ha⟩ := hy
  obtain ⟨B,hB,hb⟩ := hz
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with n hn hm
  refine ⟨mul_pos hn.1 hm.1,fun a => mul_pos (hn.2.1 a) (hm.2.1 a),?_⟩
  refine le_trans ((p n).expect_mono ?_) ((le_of_eq (ProbDist.expect_add _ _ _)).trans
    (add_le_add hn.2.2 hm.2.2))
  intro a
  rw [Real.log_mul (hn.2.1 a).ne' (hm.2.1 a).ne', Real.log_mul hn.1.ne' hm.1.ne',
    add_sub_add_comm]
  exact abs_add_le _ _

theorem const_mul {c : ℝ} (hc : 0 < c) (hy : HasLogRate p Y r) :
    HasLogRate p (fun n a => c * Y n a) r :=
  ((constant hc).mul hy).congr (Eventually.of_forall fun _ _ => rfl)
    (Eventually.of_forall fun n => one_mul (r n))

private theorem log_sum {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) :
    Real.log (x+y) - Real.log (a+b) ≤
      |Real.log x - Real.log a| + |Real.log y - Real.log b| := by
  let l := |Real.log x - Real.log a| + |Real.log y - Real.log b|
  have h₁ : Real.log x ≤ l + Real.log a := by
    rw [← sub_le_iff_le_add]
    exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
  have h₂ : Real.log y ≤ l + Real.log b := by
    rw [← sub_le_iff_le_add]
    exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_log (add_pos hx hy),
    Real.exp_add, Real.exp_log (add_pos ha hb),mul_add]
  have hx' := Real.exp_le_exp.mpr h₁
  have hy' := Real.exp_le_exp.mpr h₂
  rw [Real.exp_log hx,Real.exp_add,Real.exp_log ha] at hx'
  rw [Real.exp_log hy,Real.exp_add,Real.exp_log hb] at hy'
  exact add_le_add hx' hy'

theorem add (hy : HasLogRate p Y r) (hz : HasLogRate p Z s) :
    HasLogRate p (fun n a => Y n a + Z n a) (fun n => r n + s n) := by
  obtain ⟨A,hA,ha⟩ := hy
  obtain ⟨B,hB,hb⟩ := hz
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb] with n hn hm
  refine ⟨add_pos hn.1 hm.1,fun a => add_pos (hn.2.1 a) (hm.2.1 a),?_⟩
  refine le_trans ((p n).expect_mono ?_) ((le_of_eq (ProbDist.expect_add _ _ _)).trans
    (add_le_add hn.2.2 hm.2.2))
  intro a
  refine abs_sub_le_iff.mpr ⟨log_sum (hn.2.1 a) (hm.2.1 a) hn.1 hm.1,?_⟩
  rw [abs_sub_comm (Real.log (Y n a)),abs_sub_comm (Real.log (Z n a))]
  exact log_sum hn.1 hm.1 (hn.2.1 a) (hm.2.1 a)

theorem sandwich (hy : HasLogRate p Y r) (hz : HasLogRate p Z r)
    (hw : ∀ᶠ n in atTop, ∀ a, Y n a ≤ W n a ∧ W n a ≤ Z n a) :
    HasLogRate p W r := by
  obtain ⟨A,hA,ha⟩ := hy
  obtain ⟨B,hB,hb⟩ := hz
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb,hw] with n hn hm he
  refine ⟨hn.1,fun a => (hn.2.1 a).trans_le (he a).1,?_⟩
  refine le_trans ((p n).expect_mono ?_) ((le_of_eq (ProbDist.expect_add _ _ _)).trans
    (add_le_add hn.2.2 hm.2.2))
  intro a
  have hy := hn.2.1 a
  have hl := Real.log_le_log hy (he a).1
  have hu := Real.log_le_log (hy.trans_le (he a).1) (he a).2
  refine abs_le.mpr ⟨?_,?_⟩
  · have hh := neg_le_abs (Real.log (Y n a) - Real.log (r n))
    linarith only [hl,hh,abs_nonneg (Real.log (Z n a) - Real.log (r n))]
  have hh := le_abs_self (Real.log (Z n a) - Real.log (r n))
  linarith only [hu,hh,abs_nonneg (Real.log (Y n a) - Real.log (r n))]

/-- The two posterior probabilities inherit simultaneous rates from
the odds, including when the relative prior weight depends on n. -/
theorem probabilities (hy : HasLogRate p Y r) :
    HasLogRate p (fun n a => 1 / (1 + Y n a)) (fun n => 1 / (1 + r n)) ∧
      HasLogRate p (fun n a => 1 - 1 / (1 + Y n a)) (fun n => r n / (1 + r n)) := by
  have h₁ : HasLogRate p (fun _ _ => 1) (fun _ => 1) := constant zero_lt_one
  have ht := h₁.add hy
  refine ⟨h₁.div ht,(hy.div ht).congr ?_ (Eventually.of_forall fun _ => rfl)⟩
  obtain ⟨_,_,he⟩ := hy
  filter_upwards [he] with n hn a
  have hp := hn.2.1 a
  field_simp
  ring

private theorem between_logs {x y z r : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : z ∈ Set.Icc (min x y) (max x y)) :
    |Real.log z - Real.log r| ≤ |Real.log x - Real.log r| + |Real.log y - Real.log r| := by
  have hp := (lt_min hx hy).trans_le hz.1
  have ha := (le_abs_self (Real.log x - Real.log r)).trans
    (le_add_of_nonneg_right (abs_nonneg (Real.log y - Real.log r)))
  have hb := (le_abs_self (Real.log y - Real.log r)).trans
    (le_add_of_nonneg_left (abs_nonneg (Real.log x - Real.log r)))
  have hc := (neg_le_abs (Real.log x - Real.log r)).trans
    (le_add_of_nonneg_right (abs_nonneg (Real.log y - Real.log r)))
  have hd := (neg_le_abs (Real.log y - Real.log r)).trans
    (le_add_of_nonneg_left (abs_nonneg (Real.log x - Real.log r)))
  rw [abs_le]
  constructor
  · rcases min_le_iff.mp hz.1 with h|h
    · linarith only [hc,Real.log_le_log hx h]
    linarith only [hd,Real.log_le_log hy h]
  · rcases le_max_iff.mp hz.2 with h|h
    · linarith only [ha,Real.log_le_log hp h]
    linarith only [hb,Real.log_le_log hp h]

theorem between (hy : HasLogRate p Y r) (hz : HasLogRate p Z r)
    (hw : ∀ᶠ n in atTop, ∀ a, W n a ∈ Set.Icc (min (Y n a) (Z n a)) (max (Y n a) (Z n a))) :
    HasLogRate p W r := by
  obtain ⟨A,hA,ha⟩ := hy
  obtain ⟨B,hB,hb⟩ := hz
  refine ⟨A+B,add_pos hA hB,?_⟩
  filter_upwards [ha,hb,hw] with n hn hm he
  refine ⟨hn.1,fun a => (lt_min (hn.2.1 a) (hm.2.1 a)).trans_le (he a).1,?_⟩
  exact le_trans ((p n).expect_mono fun a => between_logs (r := r n)
    (hn.2.1 a) (hm.2.1 a) (he a)) ((le_of_eq (ProbDist.expect_add _ _ _)).trans
      (add_le_add hn.2.2 hm.2.2))

open Asymptotics in
theorem mean_upper (hy : HasLogRate p Y r)
    (hu : (fun n => (p n).expect (Y n)) =O[atTop] r) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, (p n).expect (Y n) ≤ C * r n := by
  obtain ⟨C,hC,h⟩ := hu.exists_pos
  obtain ⟨_,_,hr⟩ := hy
  refine ⟨C,hC,?_⟩
  filter_upwards [h.bound,hr] with n hn hp
  simp only [Real.norm_eq_abs,abs_of_pos hp.1] at hn
  exact (le_abs_self _).trans hn

end Rati.SLT.HasLogRate
