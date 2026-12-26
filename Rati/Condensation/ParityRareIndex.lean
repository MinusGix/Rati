/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLowerRisk

/-!
# What if many local reports are rare?

The special index is frequent. All other indices have a common
small mass. This gives lower bounds for total bit error without
assuming a lower bound on the frequency of every report.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit.Indexed
open Real Set TwoReader Masks Words Law Rati.Learning Rati.Learning.Coordinate

variable {I : Type} [Fintype I] (n : Noise) (N : ℕ)
  (α : Law (Option I)) {q : ℝ}

def rare (I : Type) [Fintype I] (q : ℝ) (lo : 0 < q) (hi : Fintype.card I * q < 1) :
    Law (Option I) where
  p := {
    prob := fun i => match i with
      | none => 1 - Fintype.card I * q
      | some _ => q
    nonneg := by
      rintro (_|i)
      · exact (sub_pos.mpr hi).le
      exact lo.le
    sum_eq_one := by
      rw [Fintype.sum_option,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact sub_add_cancel _ _ }
  pos := by
    rintro (_|i)
    · exact sub_pos.mpr hi
    exact lo

variable (same : ∀ i, α.p (some i) = q) (small : N * q * (1 - 2 * n.p) ^ 2 ≤ 1 / 2)
include same small

theorem rare_lower (i : I) : 1 / 8 ≤ residual n α N (some i) := by
  let x := α.p (some i) * (1 - 2 * n.p)^2
  have le : x ≤ 1 := (mul_le_of_le_one_right (α.pos _).le
    (pow_le_one₀ (signal_range n).1 (signal_range n).2)).trans (α.p.le_one _)
  have h := one_add_mul_le_pow (show -2 ≤ -x by linarith only [le]) N
  rw [← sub_eq_add_neg] at h
  have j : (N : ℝ) * x ≤ 1/2 := by unfold x; rw [same,← mul_assoc]; exact small
  change 1/8 ≤ (1-x)^N / 4
  linarith only [j,h]

variable [DecidableEq I] (M : Channel (Fin N → Datum (Option I)) (Labeling (Option I)) ℝ)

theorem rare_mean :
    Fintype.card I * q / 8 ≤ average α.p (channel n) N M (error n α none) := by
  refine le_trans ?_ (mean_bound n α none N M)
  rw [Fintype.sum_option]
  have h (i : I) : q / 8 ≤ α.p (some i) * residual n α N (some i) := by
    rw [← same i]
    linarith only [mul_le_mul_of_nonneg_left (rare_lower n N α same small i)
      (α.pos (some i)).le]
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at b
  linarith only [b,mul_nonneg (α.pos none).le (residual_range n α N none).1]

theorem rare_close (pos : 0 < q) :
    average α.p (channel n) N M (close n α none (Fintype.card I * q / 32)) ≤
      exp (-(Fintype.card I : ℝ) / 32) := by
  refine le_trans (near_exp n α none N M _ (inv_pos.mpr pos).le) (exp_le_exp.mpr ?_)
  let f (z) := (1 - exp (-q⁻¹ * α.p z)) * residual n α N z
  have h (i : I) : 1/16 ≤ f (some i) := by
    have g : exp (-1) ≤ 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
    have v : -q⁻¹ * α.p (some i) = -1 := by rw [same,neg_mul,inv_mul_cancel₀ pos.ne']
    unfold f
    rw [v]
    linarith only [mul_le_mul (show 1/2 ≤ 1 - exp (-1) by linarith only [g])
      (rare_lower n N α same small i) (by norm_num)
      (show 0 ≤ 1 - exp (-1) by linarith only [g])]
  have low : 0 ≤ f none := by
    apply mul_nonneg _ (residual_range n α N none).1
    exact sub_nonneg.mpr (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_pos.mpr pos).le) (α.pos _).le))
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at b
  rw [Fintype.sum_option,show q⁻¹ * (Fintype.card I * q / 32) = Fintype.card I / 32 by
    field_simp]
  unfold f at b low
  linarith only [b,low]

omit same small in
/-- For each sample size there is a single index law hard for all
estimators, giving both expected and high probability lower bounds. -/
theorem difficult [Nonempty I] :
    let d : ℝ := Fintype.card I
    let v := d / (d + N * (1 - 2 * n.p)^2)
    ∃ β : Law (Option I),
      ∀ C : Channel (Fin N → Datum (Option I)) (Labeling (Option I)) ℝ,
      v / 16 ≤ average β.p (channel n) N C (error n β none) ∧
      average β.p (channel n) N C (close n β none (v/64)) ≤ exp (-d/32) := by
  let d : ℝ := Fintype.card I
  let s := N * (1 - 2 * n.p)^2
  have dp : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have sp : 0 ≤ s := by unfold s; positivity
  let a := 1 / (2 * (d + s))
  have ap : 0 < a := by unfold a; positivity
  have eq : a * (2 * (d + s)) = 1 := one_div_mul_cancel (by positivity)
  have h : d * a < 1 := by linarith only [eq,mul_nonneg ap.le sp]
  have k : N * a * (1 - 2 * n.p)^2 ≤ 1/2 := by
    have le : a*s ≤ 1/2 := by linarith only [eq,mul_nonneg ap.le dp.le]
    unfold s at le
    linarith only [le]
  let β := rare I a ap h
  have w (i) : β.p (some i) = a := rfl
  refine ⟨β,fun C => ?_⟩
  have t : Fintype.card I * a = d / (d + s) / 2 := by
    change d * (1 / (2 * (d+s))) = _
    rw [one_div,mul_inv_rev]
    ring
  have r := rare_mean n N β w k C
  have l := rare_close n N β w k C ap
  rw [t] at r l
  change d / (d+s) / 16 ≤ _ ∧ average _ _ _ _ (close _ _ _ (d / (d+s) / 64)) ≤ _
  constructor
  · linarith only [r]
  rwa [show d / (d+s) / 64 = d / (d+s) / 2 / 32 by ring]

end Rati.Condensation.NoisyParity.Refined.Fit.Indexed
