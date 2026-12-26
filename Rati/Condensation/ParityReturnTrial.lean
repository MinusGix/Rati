/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReturnSearch

/-!
# Intervals from inexact marks

A pair of ordinary trial probabilities suffices. The singleton
costs need only fit between two known budgets. The entire spread
of the three costs contracts towards the joint cost.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Budget
open Real Set

variable {n : Noise} {t u y x z : ℝ}

/-- If both singleton costs are between t and u, the remaining cost is
between those at the two filled pairs. Neither inverse is needed to test it. -/
theorem feedback_bounds (ht : t ∈ range n) (hu : u ∈ range n)
    (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (ha : left n.p x z ∈ Icc t u) (hb : side n.p x ∈ Icc t u) :
    min n.target (joint n.p x z) ∈ Icc (feedback n u) (feedback n t) := by
  refine ⟨min_le_min_left _ (remaining_le n (budget hu) hx hz hb.2 ha.2),min_le_min_left _ ?_⟩
  have l : firstMark n t ≤ x := (fill_le_iff n (budget ht) zero_lt_one hx).mpr
    (by rw [left_zero]; exact hb.1)
  have m := (first_spec n (budget ht)).1.2
  have r : secondMark n t ≤ z := (fill_le_iff n (budget ht) m hz).mpr
    (ha.1.trans (left_anti n l hz))
  have q := (marks_le n (budget hu) hx hz hb.2 ha.2).1.trans_lt (first_spec n (budget hu)).1.2
  have w := (second_spec n (budget ht)).1.2
  exact ((joint_strict_right n q).antitoneOn w.le hz.2 r).trans
    ((joint_strict_left n w).antitoneOn m.le hx.2 l)

variable {s : Segment}

/-- The interval formed from the two singleton bounds and the joint
reply, contracted by a factor of four towards that reply. -/
def quarter (t u y : ℝ) : Segment :=
  ⟨(3*y + min t y)/4,(3*y + max u y)/4⟩

theorem quarter_width (t u y : ℝ) :
    (quarter t u y).width = (max u y - min t y)/4 := by
  simp only [Segment.width,quarter]
  ring

/-- Keep an existing enclosure by clipping the reply before interpolating.
The singleton costs may differ and the query may be off center. -/
theorem quarter_encloses (h : optimum n ∈ s.points) (ht : t ∈ range n) (hu : u ∈ range n)
    (hy : y ∈ Icc (feedback n u) (feedback n t)) :
    optimum n ∈ (quarter t u (s.clip y)).points := by
  have a := (optimum_iff n).mp rfl
  have le {v w} (hv : v ∈ range n) (hw : w ∈ range n) (l : v ≤ w) :
      feedback n v - feedback n w ≤ (1/3) * (w-v) :=
    (drop hv hw l).2.trans (mul_le_mul_of_nonneg_right (rate_range n).2 (sub_nonneg.mpr l))
  rw [Segment.points,quarter,mem_Icc]
  dsimp only
  constructor
  · rcases le_total y (optimum n) with l|l
    · have m := (s.clip_le l).1
      rw [Segment.clip_eq h] at m
      linarith only [m,min_le_right t (s.clip y)]
    have m := (s.clip_le l).2
    rw [Segment.clip_eq h] at m
    rcases le_total t (optimum n) with e|e
    · have q := le ht a.1 e
      rw [a.2] at q
      linarith only [hy.2,q,m,min_le_left t (s.clip y)]
    have q := antitone n a.1 ht e
    rw [a.2] at q
    linarith only [hy.2,q,m,min_le_right t (s.clip y)]
  rcases le_total (optimum n) y with l|l
  · have m := (s.clip_le l).1
    rw [Segment.clip_eq h] at m
    linarith only [m,le_max_right u (s.clip y)]
  have m := (s.clip_le l).2
  rw [Segment.clip_eq h] at m
  rcases le_total (optimum n) u with e|e
  · have q := le a.1 hu e
    rw [a.2] at q
    linarith only [hy.1,q,m,le_max_left u (s.clip y)]
  have q := antitone n hu a.1 e
  rw [a.2] at q
  linarith only [hy.1,q,m,le_max_right u (s.clip y)]

/-- An enclosure from a pair of approximate marks. Use any
enclosing interval, including the whole range of budgets. -/
theorem trial (h : optimum n ∈ s.points) (lo : 0 ≤ t) (hi : u ≤ n.target)
    (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (ha : left n.p x z ∈ Icc t u) (hb : side n.p x ∈ Icc t u) :
    optimum n ∈ (quarter t u (s.clip (min n.target (joint n.p x z)))).points := by
  have l := ha.1.trans ha.2
  have p : t ∈ range n := ⟨lo,l.trans hi⟩
  have q : u ∈ range n := ⟨lo.trans l,hi⟩
  exact quarter_encloses h p q (feedback_bounds p q hx hz ha hb)

/-- If both singleton bounds are in the old interval, the new
interval stays inside and shrinks by at least fourfold. -/
theorem quarter_nested (ht : t ∈ s.points) (hu : u ∈ s.points) (y : ℝ) :
    (quarter t u (s.clip y)).points ⊆ s.points ∧
    (quarter t u (s.clip y)).width ≤ s.width/4 := by
  have c := Segment.clip_mem (ht.1.trans ht.2) y
  have l := le_min ht.1 c.1
  have r := max_le hu.2 c.2
  rw [quarter_width,Segment.width]
  refine ⟨fun x hx => ?_,div_le_div_of_nonneg_right (sub_le_sub r l) (by norm_num)⟩
  rw [Segment.points,quarter,mem_Icc] at hx
  dsimp only at hx
  exact ⟨by linarith only [hx.1,l,c.1],by linarith only [hx.2,r,c.2]⟩

/-- A singleton error of ε nats relative to the midpoint costs
at most ε/4 extra width. This applies to actual, rounded mark pairs. -/
theorem quarter_error {ε : ℝ} (ht : t ∈ s.points) (hu : u ∈ s.points)
    (lo : s.center - ε ≤ t) (hi : u ≤ s.center + ε) (y : ℝ) :
    (quarter t u (s.clip y)).width ≤ s.width/8 + ε/4 := by
  have c := Segment.clip_mem (ht.1.trans ht.2) y
  rw [quarter_width,Segment.width,div_le_iff₀ (by norm_num : (0 : ℝ) < 4),
    sub_le_comm,le_min_iff]
  unfold Segment.center at lo hi
  constructor <;> rw [sub_le_iff_le_add,max_le_iff] <;> constructor <;>
    linarith only [ht.1,ht.2,hu.1,hu.2,c.1,c.2,lo,hi]

/-- In particular if a priority trial already costs at most the old
minimum, its three costs enclose the answer in just the quarter of
their span nearest the joint cost, on each side. -/
theorem refined (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (ha : left n.p x z ∈ range n) (hb : side n.p x ∈ range n)
    (hj : joint n.p x z ∈ range n) :
    optimum n ∈ (quarter (min (left n.p x z) (side n.p x))
      (max (left n.p x z) (side n.p x)) (joint n.p x z)).points := by
  let s : Segment := ⟨0,n.target⟩
  have h : optimum n ∈ s.points := ((optimum_iff n).mp rfl).1
  have c := trial h (le_min ha.1 hb.1) (max_le ha.2 hb.2) hx hz
    ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩
  rwa [min_eq_right hj.2,Segment.clip_eq (show joint n.p x z ∈ s.points from hj)] at c

end Rati.Condensation.NoisyParity.Masks.Priority.Budget
