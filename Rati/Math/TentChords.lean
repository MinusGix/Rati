/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rati.Math.TentCurves
import Mathlib.Tactic.Linarith

/-!
# How high can a chord of the gap rise?

At any point of the central interval, every chord lies at most
a squared over twice (1 + 2a) above the benchmark. The functions
need neither smoothness nor symmetry.
-/

public section
noncomputable section
namespace Rati.Math.Tent
open Set

variable {a B x z r s t : ℝ} {f g : ℝ → ℝ}

/-- Bound a chord at the left edge of the permitted interval. -/
theorem at_edge (ha : 0 < a) (a₁ : 2 * a ≤ 1) (hr : 2 * a ≤ r)
    (hx : 0 ≤ x) (xa : x < a) (az : a ≤ z) (hz : z ≤ r)
    (F : Profile r f) (G : Profile r g) (h : Bound a r B f g) :
    (z - a) * (f x - g x - B) + (a - x) * (f z - g z - B) ≤
      (z - x) * premium a := by
  have k := xa.trans_le az
  have l := F.bounds x ⟨hx,k.le.trans hz⟩
  have w := F.bounds z ⟨hx.trans k.le,hz⟩
  obtain ⟨p,e⟩ : ∃ p, (z - x) * p = z * f x - x * f z :=
    ⟨_,mul_div_cancel₀ _ (sub_pos.mpr k).ne'⟩
  have i := limits ha hr hx xa az hz F G h e
  have u : f x ∈ Icc 0 x := ⟨l.1,l.2.trans (min_le_left _ _)⟩
  rcases lt_or_ge (r - z) a with y|y
  · obtain ⟨q,j⟩ : ∃ q, (z - x) * q = (r - x) * f z - (r - z) * f x :=
      ⟨_,mul_div_cancel₀ _ (sub_pos.mpr k).ne'⟩
    have b := limits (p := q) ha hr (sub_nonneg.mpr hz) y
      (show a ≤ r - x by linarith only [hr,xa]) (sub_le_self _ hx) F.flip G.flip h.flip
      (by simp only [reflect,sub_sub_cancel]; linarith only [j])
    simp only [reflect,sub_sub_cancel] at b
    exact two_ends (y := r - z) ha a₁ (by linarith only [hr]) xa y (sub_nonneg.mpr hz)
      u ⟨w.1,w.2.trans (min_le_right _ _)⟩ e (by linarith only [j]) i b
  exact one_end ha xa az hx u.2 w.1 e i
    (sub_nonpos.mpr (h.middle ha.le az (by linarith only [y])))

private theorem larger_left (ha : 0 < a) (a₁ : 2 * a ≤ 1) (hr : 2 * a ≤ r)
    (hx : 0 ≤ x) (xz : x ≤ z) (hz : z ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (m : s + t = 1)
    (v : s * x + t * z ∈ Icc a (r - a))
    (F : Profile r f) (G : Profile r g) (h : Bound a r B f g)
    (o : f z - g z ≤ f x - g x) :
    s * (f x - g x) + t * (f z - g z) ≤ B + premium a := by
  have l : a ≤ z := by
    linarith only [v.1,mul_le_mul_of_nonneg_left xz hs,congrArg (· * z) m]
  rcases lt_or_ge x a with b|b
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr (b.trans_le l))
    linarith only [at_edge ha a₁ hr hx b l hz F G h,
      mul_nonneg (sub_nonneg.mpr v.1) (sub_nonneg.mpr o),
      congrArg (· * (z * (f x - g x) - x * (f z - g z))) m]
  have r : x ≤ r - a := by
    linarith only [v.2,mul_le_mul_of_nonneg_left xz ht,congrArg (· * x) m]
  linarith only [mul_le_mul_of_nonneg_left o ht,congrArg (· * (f x - g x)) m,
    h.middle ha.le b r,premium_nonneg ha.le]

/-- Universal upper bound for the concave envelope of a gap.
The two endpoints of a chord may be outside the interval. -/
theorem chord (ha : 0 < a) (a₁ : 2 * a ≤ 1) (hr : 2 * a ≤ r)
    (hx : 0 ≤ x) (xz : x ≤ z) (hz : z ≤ r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (m : s + t = 1)
    (v : s * x + t * z ∈ Icc a (r - a))
    (F : Profile r f) (G : Profile r g) (h : Bound a r B f g) :
    s * (f x - g x) + t * (f z - g z) ≤ B + premium a := by
  rcases le_total (f z - g z) (f x - g x) with e|e
  · exact larger_left ha a₁ hr hx xz hz hs ht m v F G h e
  have b : t * (r - z) + s * (r - x) ∈ Icc a (r - a) := by
    constructor <;> linarith only [v.1,v.2,congrArg (· * r) m]
  have j := larger_left ha a₁ hr (sub_nonneg.mpr hz) (sub_le_sub_left xz r)
    (sub_le_self r hx) ht hs ((add_comm _ _).trans m) b F.flip G.flip h.flip
    (by simpa only [reflect,sub_sub_cancel] using e)
  rw [add_comm]
  simpa only [reflect,sub_sub_cancel] using j

end Rati.Math.Tent
