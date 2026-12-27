/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateComparison

/-!
# The upper boundary of a finite family of planar points

A point with a prescribed first coordinate is high enough for a
line through it to lie above the data iff every chord at that
coordinate is below it. Repetitions and end points are allowed.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {I : Type*} [Finite I] (x f : I → ℝ)

/-- All same-position values and all two-point interpolations. -/
def Above (p ε : ℝ) : Prop :=
  ∀ i j, x i ≤ x j → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a * x i + b * x j = p → a * f i + b * f j ≤ ε

omit [Finite I] in
theorem Above.point {p ε : ℝ} (h : Above x f p ε) {i} (e : x i = p) :
    f i ≤ ε := by simpa using h i i le_rfl 1 0 zero_le_one le_rfl (by ring) (by simp [e])

omit [Finite I] in
theorem Above.chord {p ε : ℝ} (h : Above x f p ε) {i j} (a : x i ≤ p) (b : p ≤ x j)
    (e : x i < x j) :
    (x j - p) * f i + (p - x i) * f j ≤ (x j - x i) * ε := by
  have l := sub_pos.mpr e
  have t := h i j e.le ((x j - p) / (x j - x i)) ((p - x i) / (x j - x i))
    (div_nonneg (sub_nonneg.mpr b) l.le) (div_nonneg (sub_nonneg.mpr a) l.le)
    (by field_simp; ring) (by field_simp; ring)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ l,mul_comm ε] at t
  exact t

omit [Finite I] in
theorem above_of_line {p ε d : ℝ} (h : ∀ i, f i ≤ ε + d * (x i - p)) :
    Above x f p ε := by
  intro i j _ a b q r z e
  have m : a * (ε + d * (x i - p)) + b * (ε + d * (x j - p)) = ε := by
    linear_combination (ε - d * p) * z + d * e
  exact (add_le_add (mul_le_mul_of_nonneg_left (h i) q)
    (mul_le_mul_of_nonneg_left (h j) r)).trans_eq m

theorem line_of_above {p ε : ℝ} (h : Above x f p ε) :
    ∃ d, ∀ i, f i ≤ ε + d * (x i - p) := by
  classical
  let := Fintype.ofFinite I
  let r i := (f i - ε) / (x i - p)
  let a := Finset.univ.filter fun i => p < x i
  let b := Finset.univ.filter fun i => x i < p
  have compatible (i) (hi : i ∈ b) (j) (hj : j ∈ a) : r j ≤ r i := by
    have l := (Finset.mem_filter.mp hi).2
    have u := (Finset.mem_filter.mp hj).2
    rw [show r i = (ε - f i) / (p - x i) from (neg_div_neg_eq _ _).symm.trans
      (by rw [neg_sub,neg_sub])]
    exact (div_le_div_iff₀ (sub_pos.mpr u) (sub_pos.mpr l)).mpr
      (by linarith only [Above.chord x f h l.le u.le (l.trans u)])
  obtain ⟨d,l,u⟩ : ∃ d, (∀ i ∈ b, d ≤ r i) ∧ ∀ j ∈ a, r j ≤ d := by
    rcases a.eq_empty_or_nonempty with ea|na
    · rcases b.eq_empty_or_nonempty with eb|nb
      · exact ⟨0,by simp [eb],by simp [ea]⟩
      obtain ⟨i,_,e⟩ := b.exists_min_image r nb
      exact ⟨r i,e,by simp [ea]⟩
    obtain ⟨j,m,e⟩ := a.exists_max_image r na
    exact ⟨r j,fun i v => compatible i v j m,e⟩
  refine ⟨d,fun i => ?_⟩
  rcases lt_trichotomy (x i) p with e|e|e
  · exact sub_le_iff_le_add'.mp ((le_div_iff_of_neg (sub_neg.mpr e)).mp
      (l i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩)))
  · simpa [e] using Above.point x f h e
  exact sub_le_iff_le_add'.mp ((div_le_iff₀ (sub_pos.mpr e)).mp
    (u i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,e⟩)))

end Rati.Learning.Channel.TwoState
