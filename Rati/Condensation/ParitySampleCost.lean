/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLowerRisk
import Rati.Condensation.ParityExactTail

/-!
# Matching orders for exact recovery

With d possible indices the first reader has 2d possible names.
The second uses two. The same squared signal strength and d times
the logarithm of d appear in both bounds, uniformly over the noise.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit.Indexed
open Real Set TwoReader Masks Words Law Rati.Learning Rati.Learning.Coordinate

variable {I : Type} [Fintype I] (n : Noise) (α : Law I) (o : I)
  [DecidableEq I] (N : ℕ) (M : Channel (Fin N → Datum I) (Labeling I) ℝ)

omit [DecidableEq I] in
theorem residual_lower (i : I) (small : α.p i ≤ 1 / 2) :
    exp (-2 * N * α.p i * (1 - 2 * n.p)^2) / 4 ≤ residual n α N i := by
  let v := α.p i * (1 - 2 * n.p)^2
  have lo : 0 ≤ v := mul_nonneg (α.pos i).le (sq_nonneg _)
  have hi : v ≤ 1/2 :=
    (mul_le_of_le_one_right (α.pos i).le
      (pow_le_one₀ (signal_range n).1 (signal_range n).2)).trans small
  have h : exp (-(2*v)) ≤ 1 - v := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (2*v))
      (show 0 ≤ 1-v by linarith only [hi]),mul_nonneg lo (sub_nonneg.mpr hi)]
  rw [show -2 * (N : ℝ) * α.p i * (1 - 2 * n.p)^2 = N * (-(2*v)) by unfold v; ring,
    exp_nat_mul]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le h N) (by norm_num)

variable [Nonempty I]

theorem balanced_exact (hd : 2 ≤ Fintype.card I) :
    let d : ℝ := Fintype.card I
    average (uniform I).p (channel n) N M (success o) ≤
      exp (-(d/4) * exp (-2 * N * (1 - 2 * n.p)^2 / d)) := by
  let d : ℝ := Fintype.card I
  have two : (2 : ℝ) ≤ d := Nat.cast_le.mpr hd |>.trans' (by norm_num)
  have h (i : I) : exp (-2 * N * (1 - 2 * n.p)^2 / d) / 4 ≤
      residual n (uniform I) N i := by
    have m : (uniform I).p i = d⁻¹ := rfl
    refine le_trans ?_ (residual_lower n _ N i (by
      rw [m,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) two))
    rw [m,div_eq_mul_inv _ d,mul_right_comm _ d⁻¹]
  have le := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at le
  refine le_trans (exact_exp n (uniform I) o N M) (exp_le_exp.mpr ?_)
  dsimp only [d] at le
  linarith only [le]

theorem necessary (hd : 2 ≤ Fintype.card I) {δ : ℝ} (pos : 0 < δ) (small : δ ≤ 1 / 2)
    (h : 1 - δ ≤ average (uniform I).p (channel n) N M (success o)) :
    let d : ℝ := Fintype.card I
    d * log (d / (8 * δ)) ≤ 2 * N * (1 - 2 * n.p)^2 := by
  let d : ℝ := Fintype.card I
  have dp : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  let a := 2 * N * (1 - 2 * n.p)^2 / d
  let z := d / 4 * exp (-a)
  have hp : 0 ≤ z := by unfold z; positivity
  have miss : 1 - δ ≤ exp (-z) := by
    refine (h.trans (balanced_exact n o N M hd)).trans ?_
    unfold z a d
    rw [exp_le_exp]
    exact le_of_eq (by ring_nf)
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at miss
  have le : z ≤ 2 * δ := by
    linarith only [miss,mul_le_mul_of_nonneg_left (add_one_le_exp z)
      (show 0 ≤ 1 - δ by linarith only [small]),mul_le_mul_of_nonneg_right small hp]
  have l : log (d / (8 * δ)) ≤ a := by
    rw [log_le_iff_le_exp (by positivity),div_le_iff₀ (by positivity)]
    unfold z at le
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at le
    linarith only [le]
  exact (le_div_iff₀' dp).mp l

omit [DecidableEq I] in
theorem enough [NeZero N] (θ : I → Bool) {δ : ℝ} (pos : 0 < δ)
    (h : 512 * (Fintype.card I : ℝ) * log (40 * Fintype.card I / δ) ≤
      N * (1 - 2 * n.p) ^ 2) :
    ((law n (uniform I) θ).iid N).chance (missed (view o) (truth θ)) ≤ δ := by
  let d : ℝ := Fintype.card I
  have dp : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have lo (i w) : d⁻¹ / 2 ≤ (law n (uniform I) θ).mass (view o i) (view o i w) := by
    cases i
    · exact (left_mass n (uniform I) o θ w.1 w.2.1).symm.le
    refine le_trans ?_ (right_mass n (uniform I) o θ w.2.2).symm.le
    exact div_le_div_of_nonneg_right ((uniform I).p.le_one o) (by norm_num)
  refine (exact_minimum N (experiment n _ o θ) lo).trans ?_
  rw [Fintype.card_prod,Fintype.card_bool]
  push_cast
  change 20 * (d * 2) * exp _ ≤ δ
  rw [mul_comm,← le_div_iff₀ (by positivity),← le_log_iff_exp_le (by positivity)]
  rw [show δ / (20 * (d * 2)) = (40*d/δ)⁻¹ by rw [inv_div]; ring,
    log_inv]
  have k : log (40*d/δ) ≤ N * (1 - 2 * n.p)^2 / (512*d) :=
    (le_div_iff₀' (by positivity)).mpr h
  rw [div_eq_mul_inv _ (512*d),mul_inv_rev] at k
  linarith only [k]

end Rati.Condensation.NoisyParity.Refined.Fit.Indexed
