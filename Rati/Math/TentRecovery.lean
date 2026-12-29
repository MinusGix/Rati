/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rati.Math.TentCurves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounding a concave testing risk by one observation

If the risk at the midpoint is g, the left side of the curve lies
below the tent and the line through (r/2,g) and (r,0). Their
intersection gives the sharp upper bound even with a prior weight.
-/

public section
noncomputable section
namespace Rati.Math.Tent
open Set

variable {r g a x : ℝ} {f : ℝ → ℝ}

def meeting (r g : ℝ) := 2 * g * r / (r + 2 * g)

theorem meeting_eq (p : 0 < r) (h : 0 ≤ g) :
    (r + 2 * g) * meeting r g = 2 * g * r :=
  mul_div_cancel₀ _ (by linarith only [p,h])

theorem meeting_mem (p : 0 < r) (h : g ∈ Icc 0 (r / 2)) :
    meeting r g ∈ Icc 0 (r / 2) := by
  have d : 0 < r + 2 * g := by linarith only [p,h.1]
  refine ⟨div_nonneg (mul_nonneg (mul_nonneg zero_le_two h.1) p.le) d.le,
    (div_le_iff₀ d).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_left h.2 p.le]

theorem meeting_le (p : 0 < r) (h : 0 ≤ g) : meeting r g ≤ 2 * g := by
  apply (div_le_iff₀ (by linarith only [p,h] : 0 < r + 2 * g)).mpr
  linarith only [sq_nonneg g]

theorem meeting_mono (p : 0 < r) {b : ℝ} (h : 0 ≤ g) (u : g ≤ b) :
    meeting r g ≤ meeting r b := by
  unfold meeting
  rw [div_le_div_iff₀ (by linarith only [p,h]) (by linarith only [p,h,u])]
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg r)]

theorem Profile.middle (F : Profile r f) (p : 0 < r) :
    f (r / 2) ∈ Icc 0 (r / 2) := by
  have v := F.bounds (r / 2) ⟨by linarith only [p],by linarith only [p]⟩
  exact ⟨v.1,v.2.trans (min_le_left _ _)⟩

private theorem Profile.left (F : Profile r f) (p : 0 < r) (h : x ∈ Icc 0 (r / 2)) :
    let m := meeting r (f (r / 2))
    f x ≤ m ∧ f x * (r - m) ≤ (r - x) * m := by
  let g := f (r / 2)
  let m := meeting r g
  have t := F.middle p
  have u : 0 ≤ g := t.1
  have e : (r + 2 * g) * m = 2 * g * r := meeting_eq p u
  have l := F.chord h.1 h.2 (show r / 2 ≤ r by linarith only [p]) le_rfl
  have z := (F.bounds r ⟨p.le,le_rfl⟩).1
  have b : r * f x ≤ 2 * g * (r - x) := by
    unfold g
    linarith only [l,mul_nonneg (sub_nonneg.mpr h.2) z]
  have v := (F.bounds x ⟨h.1,by linarith only [p,h.2]⟩).2.trans (min_le_left _ _)
  change f x ≤ m ∧ f x * (r - m) ≤ (r - x) * m
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < r + 2 * g by linarith only [p,u])
    linarith only [b,e,mul_le_mul_of_nonneg_left v u]
  have d : 0 ≤ r - m := by
    have k : m ≤ r / 2 := (meeting_mem p t).2
    linarith only [k,p]
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right b d,congrArg (fun y => y * (r - x)) e]

private theorem Profile.left_weight (F : Profile r f) (p : 0 < r) (h : x ∈ Icc 0 (r / 2))
    (q : 2 * (r - a) ≤ 1) :
    let m := meeting r (f (r / 2))
    f x * max 1 (1 + 2 * (a - m)) ≤ weight a r x * m := by
  let m := meeting r (f (r / 2))
  have t : 0 ≤ m := (meeting_mem p (F.middle p)).1
  obtain ⟨l,b⟩ := F.left p h
  have u := mul_le_mul_of_nonneg_right (show 1 ≤ weight a r x from le_max_left _ _) t
  have v := mul_le_mul_of_nonneg_right (show 1 + 2 * (a - x) ≤ weight a r x from
    (le_max_left _ _).trans (le_max_right _ _)) t
  change f x * max 1 (1 + 2 * (a - m)) ≤ weight a r x * m
  rw [mul_max_of_nonneg _ _ ((F.bounds x ⟨h.1,by linarith only [h.2,p]⟩).1)]
  change f x ≤ m at l
  change f x * (r - m) ≤ (r - x) * m at b
  have c : 0 ≤ 1 + 2 * (a - r) := by linarith only [q]
  have d := mul_le_mul_of_nonneg_right l c
  exact max_le (by linarith only [l,u]) (by linarith only [v,b,d])

theorem Profile.recovery (F : Profile r f) (p : 0 < r) (h : x ∈ Icc 0 r) :
    f x ≤ meeting r (f (r / 2)) := by
  rcases le_total x (r / 2) with l|l
  · exact (F.left p ⟨h.1,l⟩).1
  simpa only [reflect,sub_sub_cancel,show r - r / 2 = r / 2 by ring] using
    (F.flip.left p (x := r - x) ⟨sub_nonneg.mpr h.2,by linarith only [l]⟩).1

theorem Profile.weighted_recovery (F : Profile r f) (p : 0 < r) (h : x ∈ Icc 0 r)
    (q : 2 * (r - a) ≤ 1) :
    let m := meeting r (f (r / 2))
    f x * max 1 (1 + 2 * (a - m)) ≤ weight a r x * m := by
  rcases le_total x (r / 2) with l|l
  · exact F.left_weight p ⟨h.1,l⟩ q
  simpa only [reflect,sub_sub_cancel,show r - r / 2 = r / 2 by ring,weight,max_comm] using
    F.flip.left_weight p (x := r - x) ⟨sub_nonneg.mpr h.2,by linarith only [l]⟩ q

end Rati.Math.Tent
