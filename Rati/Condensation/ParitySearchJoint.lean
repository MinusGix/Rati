/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchRange
import Rati.Condensation.ParityMarkSecant

/-!
# A uniform bound on the capped joint cost

A chord to full disclosure controls the slope in either coordinate.
Capping at the gate before estimating the slope gives the same small
constant at every noise, even near zero.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set

variable (n : Noise) {x y u v : ℝ}

theorem capped_le (hx : x ∈ domain) (hy : y ∈ domain) : capped n x y ≤ 0.24 := by
  rw [capped_eq n hx hy]
  apply (min_le_left _ _).trans
  have h := min_le_left (binEntropy n.p / 2) (log 2 - binEntropy n.p)
  have k := min_le_right (binEntropy n.p / 2) (log 2 - binEntropy n.p)
  unfold Noise.target
  linarith only [h,k,Weak.ln_two.2]

theorem capped_anti (xu : x ≤ u) (hu : u ∈ domain) (yv : y ≤ v) (hv : v ∈ domain) :
    capped n u v ≤ capped n x y :=
  min_le_min le_rfl (joint_anti n xu (unit hu).2 yv (unit hv).2)

theorem capped_swap (x y : ℝ) : capped n x y = capped n y x := by
  rw [capped, capped, joint_swap]

/-- Include a zero mark by continuity in the earlier endpoint. -/
private theorem secant (hx : x ∈ domain) (hu : u ∈ domain) (hy : y ∈ domain) (xu : x ≤ u) :
    (1-u) * joint n.p x y ≤ (1-x) * joint n.p u y := by
  rcases xu.eq_or_lt with rfl | h
  · exact le_rfl
  have closed : IsClosed {z | (1-u) * joint n.p z y ≤ (1-z) * joint n.p u y} := by
    unfold joint left side entropy second
    exact isClosed_le (by fun_prop) (by fun_prop)
  have k := closure_minimal (s := Ioo (0 : ℝ) u) (t := _) (by
    intro z hz
    exact Diagonal.joint_line n hz.1 hz.2 (by linarith only [hu.2]) (by linarith only [hy.2]))
    closed
  rw [closure_Ioo (hx.1.trans_lt h).ne] at k
  exact k ⟨hx.1,h.le⟩

private theorem line (hx : x ∈ domain) (hu : u ∈ domain) (hy : y ∈ domain) (xu : x ≤ u) :
    (1-u) * capped n x y ≤ (1-x) * capped n u y := by
  have a := sub_nonneg.mpr (unit hu).2
  have b := sub_nonneg.mpr (unit hx).2
  have l : 0 ≤ gate n := (budget n).1.trans (budget n).2
  rw [capped,capped,mul_min_of_nonneg _ _ a,mul_min_of_nonneg _ _ b]
  exact min_le_min (mul_le_mul_of_nonneg_right (sub_le_sub_left xu _) l)
    (secant n hx hu hy xu)

/-- The change is at most 0.3 nats per unit of either mark. -/
theorem drop (hx : x ∈ domain) (hu : u ∈ domain) (hy : y ∈ domain) (xu : x ≤ u) :
    capped n x y - capped n u y ≤ 0.3 * (u-x) := by
  have a := sub_nonneg.mpr (capped_anti n xu hu le_rfl hy)
  linarith only [line n hx hu hy xu,
    mul_le_mul_of_nonneg_left (capped_le n hx hy) (sub_nonneg.mpr xu),
    mul_le_mul_of_nonneg_right hx.2 a,xu]

theorem move_first (hx : x ∈ domain) (hu : u ∈ domain) (hy : y ∈ domain) :
    |capped n x y - capped n u y| ≤ 0.3 * |x-u| := by
  rcases le_total x u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (capped_anti n h hu le_rfl hy)),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact drop n hx hu hy h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (capped_anti n h hx le_rfl hy)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact drop n hu hx hy h

theorem move_other (hx : x ∈ domain) (hy : y ∈ domain) (hv : v ∈ domain) :
    |capped n x y - capped n x v| ≤ 0.3 * |y-v| := by
  rw [capped_swap n x y,capped_swap n x v]
  exact move_first n hy hv hx

end Rati.Condensation.NoisyParity.Masks.Priority.Search
