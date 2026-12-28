/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Information
import Mathlib.Tactic.FieldSimp

/-! # When can mixing two forecasts improve log loss?

At an arbitrary data law Q, the expected likelihood ratio against p
tests whether moving from p toward v can strictly improve log loss.
The alternative v need not cover the support of Q. We only use mixtures
retaining a positive amount of p.
-/

noncomputable section
namespace Rati.Learning
open ProbDist

variable {X : Type*} [Fintype X] {Q p v : ProbDist X ℝ}

/-- Replacing any fraction strictly less than one of p by v cannot
strictly reduce expected log loss under Q. -/
def MixtureOptimal (Q p v : ProbDist X ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ ht' : t < 1, klDiv Q p ≤ klDiv Q (mix t ht ht'.le p v)

theorem kl_mix_gain (hp : AbsCont Q p) (v : ProbDist X ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t < 1) :
    klDiv Q p - klDiv Q (mix t ht ht'.le p v) =
      Q.expect (fun x => Real.log (1 + t * (v x / p x - 1))) := by
  rw [klDiv, klDiv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Q x = 0
  · simp [hx]
  have hp' := hp.pos_of_pos (lt_of_le_of_ne (Q.nonneg x) (Ne.symm hx))
  have hm : 0 < mix t ht ht'.le p v x :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') hp') (mul_nonneg ht (v.nonneg x))
  have he : 1 + t * (v x / p x - 1) = mix t ht ht'.le p v x / p x := by
    rw [mix_apply]
    field_simp
    ring
  dsimp only
  rw [he, Real.log_div hm.ne' hp'.ne', Real.log_div hx hp'.ne', Real.log_div hx hm.ne']
  ring

private theorem log_gain_bounds {u t : ℝ} (hu : -1 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    t * u - 2 * t ^ 2 * u ^ 2 ≤ Real.log (1 + t * u) ∧ Real.log (1 + t * u) ≤ t * u := by
  have h₀ : 1 / 2 ≤ 1 + t * u := by nlinarith
  have hp : 0 < 1 + t * u := by linarith
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos hp]⟩
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hl
  have hu' : (1 + t * u)⁻¹ ≤ 1 - (t * u - 2 * t ^ 2 * u ^ 2) := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (t * u))]
  linarith

/-- A quantitative two-sided estimate of the improvement from a small
move toward v. It remains valid if v rules out a possible outcome. -/
theorem kl_mix_bounds (hp : AbsCont Q p) (v : ProbDist X ℝ) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    let u := fun x => v x / p x - 1
    let gain := klDiv Q p - klDiv Q (mix t ht (by linarith) p v)
    t * Q.expect u - 2 * t ^ 2 * Q.expect (fun x => u x ^ 2) ≤ gain ∧
      gain ≤ t * Q.expect u := by
  intro u gain
  have he (x : X) := log_gain_bounds
    (u := u x) (by unfold u; linarith [div_nonneg (v.nonneg x) (p.nonneg x)]) ht ht'
  have hl := Q.expect_mono (fun x => (he x).1)
  have hu := Q.expect_mono (fun x => (he x).2)
  rw [expect_sub, expect_const_mul, expect_const_mul] at hl
  rw [expect_const_mul] at hu
  unfold gain
  rw [kl_mix_gain hp v ht (show t < 1 by linarith)]
  exact ⟨hl, hu⟩

theorem MixtureOptimal.iff_expect_le (hp : AbsCont Q p) :
    MixtureOptimal Q p v ↔ Q.expect (fun x => v x / p x) ≤ 1 := by
  let u := fun x => v x / p x - 1
  have hμ : Q.expect u = Q.expect (fun x => v x / p x) - 1 := by
    unfold u
    rw [expect_sub, expect_const]
  constructor
  · intro h
    by_contra! hlt
    have hu : 0 < Q.expect u := by linarith
    let B := |Q.expect (fun x => u x ^ 2)| + 1
    have hB : 0 < B := by unfold B; positivity
    let t := min (1 / 2) (Q.expect u / (4 * B))
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 / 2 := min_le_left _ _
    have hb : t * (4 * B) ≤ Q.expect u :=
      (le_div_iff₀ (by positivity : 0 < 4 * B)).mp (min_le_right _ _)
    have hB' : Q.expect (fun x => u x ^ 2) ≤ B :=
      (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    have h₁ := (kl_mix_bounds hp v ht.le ht').1
    have h₂ := h t ht.le (by linarith)
    change t * Q.expect u - 2 * t ^ 2 * Q.expect (fun x => u x ^ 2) ≤ _ at h₁
    nlinarith only [h₁, h₂, mul_le_mul_of_nonneg_left hb ht.le,
      mul_le_mul_of_nonneg_left hB' (sq_nonneg t), mul_pos ht hu]
  · intro h t ht ht'
    have hμ' : Q.expect u ≤ 0 := by linarith
    have hlog (x : X) : Real.log (1 + t * u x) ≤ t * u x := by
      have hv : -1 ≤ u x := by unfold u; linarith [div_nonneg (v.nonneg x) (p.nonneg x)]
      have hpos : 0 < 1 + t * u x := by nlinarith
      linarith [Real.log_le_sub_one_of_pos hpos]
    rw [← sub_nonpos, kl_mix_gain hp v ht ht']
    exact (Q.expect_mono hlog).trans
      ((expect_const_mul _ _ _).le.trans (mul_nonpos_of_nonneg_of_nonpos ht hμ'))

theorem MixtureOptimal.true_reference (Q v : ProbDist X ℝ) : MixtureOptimal Q Q v := by
  rw [MixtureOptimal.iff_expect_le (AbsCont.refl _)]
  refine le_trans ?_ v.sum_eq_one.le
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : Q x = 0
  · simp [hx, v.nonneg]
  exact (mul_div_cancel₀ _ hx).le

/-- If none of the forecasts can improve on p by mixing, any finite
ensemble of them has the same property. -/
theorem MixtureOptimal.bind {I : Type*} [Fintype I] (hp : AbsCont Q p)
    (ρ : ProbDist I ℝ) (m : I → ProbDist X ℝ) (h : ∀ i, MixtureOptimal Q p (m i)) :
    MixtureOptimal Q p (ρ.bind m) := by
  rw [MixtureOptimal.iff_expect_le hp]
  have hu := ρ.expect_mono fun i => (MixtureOptimal.iff_expect_le hp).mp (h i)
  rw [expect_const] at hu
  refine le_trans (le_of_eq ?_) hu
  simp only [expect, bind_apply, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A log-loss minimizer in any convex class passes the ratio test
against every member of the class. -/
theorem expect_ratio_le_of_convex_minimum {S : Set (ProbDist X ℝ)}
    (hp : AbsCont Q p) (hp' : p ∈ S) (hv : v ∈ S)
    (hconvex : ∀ p ∈ S, ∀ v ∈ S, ∀ t : ℝ, ∀ ht : 0 ≤ t, ∀ ht' : t ≤ 1,
      mix t ht ht' p v ∈ S)
    (hmin : ∀ r ∈ S, AbsCont Q r → klDiv Q p ≤ klDiv Q r) :
    Q.expect (fun x => v x / p x) ≤ 1 := by
  refine (MixtureOptimal.iff_expect_le hp).mp fun t ht ht' =>
    hmin _ (hconvex p hp' v hv t ht ht'.le) ?_
  exact fun x hx => (add_pos_of_pos_of_nonneg
    (mul_pos (sub_pos.mpr ht') (hp.pos_of_pos (lt_of_le_of_ne (Q.nonneg x) (Ne.symm hx))))
      (mul_nonneg ht (v.nonneg x))).ne'

end Rati.Learning
