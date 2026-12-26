/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityGainBounds

/-!
# How far can excess flag mass reduce the joint cost?

Compare with the square of the first pinned mark. Monotonicity allows
us to ignore shortfalls for the first estimate. The lower bound on
the gain then also rules out large shortfalls themselves.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {x y u v s t K : ℝ}

private theorem joint_step (n : Noise) (hx : x ∈ Ioc (0 : ℝ) (1 / 4))
    (hu : 0 ≤ u) (hv : v ≤ 1 / 4) (lt : u < v) :
    ∃ z ∈ Ioo u v, joint n.p (2*x) (2*u) - joint n.p (2*x) (2*v) =
      marginalGain n x z * (v-u) := by
  let f (y : ℝ) := joint n.p (2*x) (2*y)
  have c : Continuous f := by
    unfold f joint Priority.left side entropy second
    fun_prop
  have d (y : ℝ) (hy : y ∈ Ioo u v) : HasDerivAt f (-marginalGain n x y) y := by
    have b : y ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hu.trans_lt hy.1,hy.2.le.trans hv⟩
    have a := (weighted_deriv_right n (α := 0) (β := 0)
      (by constructor <;> linarith [hx.1,hx.2] : 2*x ∈ Ioo (0 : ℝ) 1)
      (by constructor <;> linarith [b.1,b.2] : 2*y ∈ Ioo (0 : ℝ) 1)).comp y
        ((hasDerivAt_id' y).const_mul 2)
    rw [marginal_eq n hx b,neg_neg]
    simpa only [Function.comp_def,weighted,zero_mul,add_zero,mul_one,
      div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using a
  obtain ⟨z,b,e⟩ := exists_hasDerivAt_eq_slope f (fun y => -marginalGain n x y) lt
    c.continuousOn d
  refine ⟨z,b,?_⟩
  unfold f at e
  linarith only [(eq_div_iff (sub_pos.mpr lt).ne').mp e]

theorem joint_move (n : Noise) (hx : x ∈ Ioc (0 : ℝ) (1 / 4))
    (hu : 0 ≤ u) (hv : v ≤ s) (le : u ≤ v) (hs : s ≤ 1 / 4)
    (bound : 2 * s ≤ (K - 1) * (1 - 2 * s) * (1 - s)) :
    joint n.p (2*x) (2*u) - joint n.p (2*x) (2*v) ≤ K * information n * (v-u) := by
  rcases le.eq_or_lt with rfl | lt
  · simp
  obtain ⟨z,hz,e⟩ := joint_step n hx hu (hv.trans hs) lt
  exact e.trans_le (mul_le_mul_of_nonneg_right (gain_cap n ⟨hx.1.le,hx.2⟩
    ⟨hu.trans hz.1.le,hz.2.le.trans hv⟩ hs bound) (sub_nonneg.mpr lt.le))

theorem joint_min_move (h : High n) (hx : x ∈ Ioc (0 : ℝ) 0.02)
    (hu : 0 ≤ u) (hv : v ≤ 0.02) (lt : u < v) :
    0.97 * information n * (v-u) ≤ joint n.p (2*x) (2*u) - joint n.p (2*x) (2*v) := by
  obtain ⟨z,hz,e⟩ := joint_step n ⟨hx.1,hx.2.trans (by norm_num)⟩ hu
    (hv.trans (by norm_num)) lt
  rw [e]
  exact mul_le_mul_of_nonneg_right (gain_floor h ⟨hx.1.le,hx.2⟩
    ⟨hu.trans hz.1.le,hz.2.le.trans hv⟩) (sub_nonneg.mpr lt.le)

/-- Total positive deviations from a common flag probability. -/
def surplus (u x y : ℝ) := max (x-u) 0 + max (y-u) 0

theorem surplus_swap (u x y : ℝ) : surplus u x y = surplus u y x := add_comm _ _

theorem surplus_nonneg (u x y : ℝ) : 0 ≤ surplus u x y :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem le_surplus (u x y : ℝ) : x + y ≤ 2*u + surplus u x y := by
  unfold surplus
  linarith only [le_max_left (x-u) 0,le_max_left (y-u) 0]

/-- The pinned joint cost is strictly below the cost on the square. -/
theorem square_gap (root : Pinned n t) (e : firstMark n t = 2 * u) :
    t < joint n.p (2*u) (2*u) := by
  obtain ⟨_,lt,hi⟩ := root.biases
  rw [← e]
  exact root.costs.2.2.symm.trans_lt
    (joint_strict_right n (lt.trans hi) (lt.trans hi).le hi.le lt)

theorem joint_surplus_from (n : Noise)
    (hu : u ∈ Ioc (0 : ℝ) s) (hx : x ≤ s) (hy : y ≤ s) (hs : s ≤ 1 / 4)
    (bound : 2 * s ≤ (K - 1) * (1 - 2 * s) * (1 - s)) :
    joint n.p (2*u) (2*u) - joint n.p (2*x) (2*y) ≤ K * information n * surplus u x y := by
  have a : max x u ∈ Ioc (0 : ℝ) s :=
    ⟨hu.1.trans_le (le_max_right _ _),max_le hx hu.2⟩
  have b : max y u ≤ s := max_le hy hu.2
  have i : 2 * max x u < 1 := by linarith only [a.2,hs]
  have j : 2 * max y u < 1 := by linarith only [b,hs]
  have xi := mul_le_mul_of_nonneg_left (le_max_left x u) zero_le_two
  have yi := mul_le_mul_of_nonneg_left (le_max_left y u) zero_le_two
  have l := (joint_strict_right n i).antitoneOn (yi.trans j.le) j.le yi
  have m := (joint_strict_left n (yi.trans_lt j)).antitoneOn (xi.trans i.le) i.le xi
  have r := joint_move n ⟨hu.1,hu.2.trans hs⟩ hu.1.le a.2 (le_max_right _ _) hs bound
  have w := joint_move n ⟨a.1,a.2.trans hs⟩ hu.1.le b (le_max_right _ _) hs bound
  rw [joint_swap _ (2*u) (2*max x u)] at r
  rw [surplus,← sub_self u,max_sub_sub_right _ _ u,max_sub_sub_right _ _ u]
  linarith only [r,w,l,m]

theorem joint_surplus (root : Pinned n t) (e : firstMark n t = 2 * u)
    (hu : u ∈ Ioc (0 : ℝ) s) (hx : x ≤ s) (hy : y ≤ s) (hs : s ≤ 1 / 4)
    (bound : 2 * s ≤ (K - 1) * (1 - 2 * s) * (1 - s)) :
    t - joint n.p (2*x) (2*y) < K * information n * surplus u x y := by
  linarith only [joint_surplus_from n hu hx hy hs bound,square_gap root e]

end Rati.Condensation.NoisyParity.Masks.Weak
