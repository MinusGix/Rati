/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagDual

/-!
# Paying for silent mass and missed agreements together

The silent contribution has curvature at least one. This absorbs
the dependence of the fee for a missed agreement on the unknown total
nonsilent probability m. Part of the same dependence may be covered
by an extra price on announcements outside both flags.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {m M k μ cap Z x y p d ν Q c L : ℝ}

private theorem log_diff {u v : ℝ} (lo : 0 < u) (le : u ≤ v) (hi : v ≤ 1) :
    v - u ≤ log v - log u := by
  have a := sub_le_mul_log_div (lo.trans_le le).le lo.le (fun _ => lo.ne')
  rw [log_div (lo.trans_le le).ne' lo.ne'] at a
  exact a.trans (mul_le_of_le_one_left (sub_nonneg.mpr (log_le_log lo le)) hi)

/-- A tangent with an explicit quadratic remainder for the silent mass. -/
theorem silent_curvature {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) (hM : M ∈ Ioc (0 : ℝ) 1) :
    (1 + log M) * u - M + (u - M) ^ 2 / 2 ≤ -negMulLog u := by
  let f (v : ℝ) := -negMulLog v - (1 + log M)*v - (v-M)^2/2
  have der (v : ℝ) (hv : 0 < v) :
      HasDerivAt f (log v - log M - (v-M)) v := by
    have a := hasDerivAt_id' v
    apply ((((hasDerivAt_negMulLog hv.ne').neg.sub (a.const_mul (1+log M)))).sub
      (((a.sub_const M).pow 2).div_const 2)).congr_deriv
    ring
  have e : f M ≤ f u := by
    rcases le_total M u with l|l
    · have h : MonotoneOn f (Icc M u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun v hv => (der v (hM.1.trans_le hv.1)).continuousAt.continuousWithinAt)
          (fun v hv =>
            (der v (hM.1.trans_le (interior_subset hv).1)).differentiableAt.differentiableWithinAt)
          ?_
        intro v hv
        have a : v ∈ Icc M u := interior_subset hv
        rw [(der v (hM.1.trans_le a.1)).deriv]
        exact sub_nonneg.mpr (log_diff hM.1 a.1 (a.2.trans hu.2))
      exact h ⟨le_rfl,l⟩ ⟨l,le_rfl⟩ l
    have h : AntitoneOn f (Icc u M) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun v hv => (der v (hu.1.trans_le hv.1)).continuousAt.continuousWithinAt)
        (fun v hv =>
            (der v (hu.1.trans_le (interior_subset hv).1)).differentiableAt.differentiableWithinAt)
        ?_
      intro v hv
      have a : v ∈ Icc u M := interior_subset hv
      rw [(der v (hu.1.trans_le a.1)).deriv]
      linarith only [log_diff (hu.1.trans_le a.1) a.2 hM.2]
    exact h ⟨le_rfl,l⟩ ⟨l,le_rfl⟩ l
  unfold f negMulLog at *
  linarith only [e]

/-- The remaining square vanishes at the tangent point when no
agreement is missed. -/
def squareCost (m M Z x y d ν : ℝ) :=
  (m - (1 - M) - (d - ν) * Z) ^ 2 / 2 + (d - ν) ^ 2 * Z * (x * y - Z) / 2

theorem square_nonneg (hz : Z ∈ Icc (0 : ℝ) (x * y)) : 0 ≤ squareCost m M Z x y d ν := by
  unfold squareCost
  have := sub_nonneg.mpr hz.2
  have := hz.1
  positivity

theorem square_exact (h : squareCost m M 0 x y d ν ≤ 0) : m = 1 - M := by
  simp only [squareCost,mul_zero,sub_zero,zero_mul,zero_div,add_zero] at h
  nlinarith [sq_nonneg (m - (1-M))]

/-- With a miss price A - d m, recover Q per missed agreement.
The variable L is nonsilent mass outside both marked sets. -/
theorem reserve {A : ℝ} (mass : m ∈ Icc (0 : ℝ) cap) (hi : cap < 1)
    (hm : M ∈ Ioc (0 : ℝ) 1) (slope : k ≤ 1 + log M) (nn : 0 ≤ μ)
    (hz : Z ∈ Icc (0 : ℝ) (x * y)) (hl : 0 ≤ L) (union : m - x - y ≤ L) (pos : 0 ≤ ν)
    (rate : Q ≤ A - d * (1 - M) - ν * (x + y - (1 - M)) - x * y * (d - ν) ^ 2 / 2) :
    k - M - μ * cap + Q * Z + squareCost m M Z x y d ν ≤
      (k - μ) * m - negMulLog (1 - m) + (A - d * m) * Z + x * y * ν * L := by
  have hu : 1-m ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr (mass.2.trans_lt hi),sub_le_self _ mass.1⟩
  have z := mul_le_mul_of_nonneg_left union (mul_nonneg hz.1 pos)
  have q := mul_le_mul_of_nonneg_right hz.2 (mul_nonneg pos hl)
  unfold squareCost
  linarith only [silent_curvature hu hm,mul_le_mul_of_nonneg_right slope hu.1.le,
    mul_le_mul_of_nonneg_left mass.2 nn,mul_le_mul_of_nonneg_right rate hz.1,z,q]

theorem miss_tangent {ζ : ℝ} (hm : 0 < m) (hz : 0 < ζ)
    (e : d = c * c / (2 * ζ ^ 2)) :
    2 * ζ * d - d * m ≤ c * c / m / 2 := by
  rw [e]
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg c) (sq_nonneg (ζ-m))]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
