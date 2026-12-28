/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchJoint

/-!
# Why one sign per coordinate suffices

Each singleton cost increases appreciably as its own mark grows.
The first mark also reduces the later cost. Both that effect and
the change in the capped joint cost have the same sign, so their
difference costs at most the larger of the two bounds.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

variable {x y u v : ℝ}

private theorem log_five : (1.6 : ℝ) ≤ log 5 := by
  have h := (ln_spec (show (0 : ℚ) < 1/5 by norm_num)).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (show (ln (1/5)).hi ≤ -1.6 by decide +kernel))
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_neg,
    Rat.cast_ofScientific] at h
  rw [one_div,log_inv] at h
  linarith only [h]

private theorem entropy_floor {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ domain) (hv : v ∈ domain) (yv : y ≤ v) :
    1.6 * (t*v-t*y) ≤ binEntropy (t*v) - binEntropy (t*y) := by
  have a := mul_le_mul_of_nonneg_left yv ht.1
  exact (mul_le_mul_of_nonneg_right log_five (sub_nonneg.mpr a)).trans
    (scaled_step (by norm_num) hy.1 yv (by linarith only [hv.2]) ht)

variable (n : Noise)

theorem left_step (hx : x ∈ domain) (hy : y ∈ domain) (hv : v ∈ domain) (yv : y ≤ v) :
    (2/3)*(v-y) ≤ left n.p x v - left n.p x y := by
  have p : n.p ∈ Icc (0 : ℝ) 1 := ⟨n.pos.le,by linarith only [n.small]⟩
  have q : 1-n.p ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr p.2,sub_le_self _ p.1⟩
  have a := entropy_floor p hy hv yv
  have b := entropy_floor q hy hv yv
  have d := sub_nonneg.mpr yv
  have c := mul_nonneg (by linarith only [hx.2] : 0 ≤ 1-x-5/6) (mul_nonneg q.1 d)
  rw [left,left]
  linarith only [a,mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (unit hx).2),c,mul_nonneg p.1 d]

theorem side_step (hx : x ∈ domain) (hu : u ∈ domain) (xu : x ≤ u) :
    (2/3)*(u-x) ≤ side n.p u - side n.p x := by
  simpa only [left_zero] using left_step n (by norm_num [domain] : (0:ℝ) ∈ domain) hx hu xu

private theorem entropy_ceiling (hy : y ∈ domain) :
    binEntropy ((1-n.p)*y) ≤ 0.5 := by
  have h := (binary_spec (show (1/6:ℚ) ∈ Ioo 0 1 by decide +kernel)).2.trans
    ((Rat.cast_le (K := ℝ)).mpr (show (Bracket.binary (1/6)).hi ≤ 0.5 by decide +kernel))
  norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_ofScientific] at h
  have m := (mul_le_of_le_one_left hy.1 (sub_le_self _ n.pos.le)).trans hy.2
  have l := mul_nonneg (by linarith only [n.small] : 0 ≤ 1-n.p) hy.1
  exact (binEntropy_strictMonoOn.monotoneOn ⟨l,by linarith only [m]⟩
    (by norm_num) m).trans (h.trans (by norm_num))

theorem lost (hy : y ∈ domain) (xu : x ≤ u) :
    left n.p x y - left n.p u y ≤ 0.25 * (u-x) := by
  rw [left,left]
  linarith only [mul_le_mul_of_nonneg_left (entropy_ceiling n hy) (sub_nonneg.mpr xu)]

def earlier (x y : ℝ) := side n.p x - capped n x y
def later (x y : ℝ) := left n.p x y - capped n x y

theorem earlier_step (hx : x ∈ domain) (hu : u ∈ domain) (hy : y ∈ domain) (xu : x ≤ u) :
    (2/3)*(u-x) ≤ earlier n u y - earlier n x y := by
  unfold earlier
  linarith only [side_step n hx hu xu,capped_anti n xu hu le_rfl hy]

theorem later_step (hx : x ∈ domain) (hy : y ∈ domain) (hv : v ∈ domain) (yv : y ≤ v) :
    (2/3)*(v-y) ≤ later n x v - later n x y := by
  unfold later
  linarith only [left_step n hx hy hv yv,capped_anti n le_rfl hx yv hv]

private theorem later_cross_one (hx : x ∈ domain) (hu : u ∈ domain) (hy : y ∈ domain)
    (xu : x ≤ u) : |later n x y - later n u y| ≤ 0.3 * |x-u| := by
  rw [abs_sub_comm x u,abs_of_nonneg (sub_nonneg.mpr xu),abs_le]
  unfold later
  constructor
  · linarith only [drop n hx hu hy xu,left_anti n xu (unit hy)]
  linarith only [lost n hy xu,capped_anti n xu hu le_rfl hy,xu]

theorem earlier_cross (hx : x ∈ domain) (hy : y ∈ domain) (hv : v ∈ domain) :
    |earlier n x y - earlier n x v| ≤ 0.3 * |y-v| := by
  rw [earlier,earlier,sub_sub_sub_cancel_left,abs_sub_comm (capped n x v)]
  exact move_other n hx hy hv

theorem later_cross (hx : x ∈ domain) (hu : u ∈ domain) (hy : y ∈ domain) :
    |later n x y - later n u y| ≤ 0.3 * |x-u| := by
  rcases le_total x u with h|h
  · exact later_cross_one n hx hu hy h
  rw [abs_sub_comm,abs_sub_comm x u]
  exact later_cross_one n hu hx hy h

end Rati.Condensation.NoisyParity.Masks.Priority.Search
