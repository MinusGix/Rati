/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReturnStep

/-!
# An interval update for decreasing feedback

For a decreasing function of Lipschitz constant k, its value at the
midpoint contracts the interval for the fixed point by k/(2+2k).
Only secant inequalities on the current interval are needed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Budget
open Real Set

/-- Closed interval for a trial budget. All bounds also allow a point. -/
structure Segment where
  lo : ℝ
  hi : ℝ

namespace Segment

variable (s : Segment)

def points := Icc s.lo s.hi
def width := s.hi - s.lo
def center := (s.lo + s.hi) / 2
def clip (y : ℝ) := max s.lo (min s.hi y)

/-- Intersect the line of slope −k through the sample with the diagonal. -/
def intercept (k t y : ℝ) := t - (t-y)/(1+k)

/-- Clip the returned value to the previous interval. Keep the segment
between this value and its intercept. -/
def shrink (k t y : ℝ) : Segment :=
  let z := s.clip y
  ⟨min z (intercept k t z),max z (intercept k t z)⟩

variable {s} {x t y z k : ℝ}

theorem center_mem (h : s.lo ≤ s.hi) : s.center ∈ s.points := by
  unfold points center
  constructor <;> linarith

theorem clip_mem (h : s.lo ≤ s.hi) (y : ℝ) : s.clip y ∈ s.points :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem clip_eq (hy : y ∈ s.points) : s.clip y = y :=
  (congrArg (max s.lo) (min_eq_right hy.2)).trans (max_eq_right hy.1)

theorem clip_le (s : Segment) (h : y ≤ z) :
    s.clip z - s.clip y ∈ Icc (0 : ℝ) (z-y) := by
  refine ⟨sub_nonneg.mpr (max_le_max le_rfl (min_le_min le_rfl h)),?_⟩
  have e : min s.hi z - min s.hi y ≤ z-y := by
    rcases le_total s.hi y with l|l
    · rw [min_eq_left l,min_eq_left (l.trans h)]
      linarith
    rw [min_eq_right l]
    exact sub_le_sub (min_le_right _ _) le_rfl
  unfold clip
  rw [sub_le_iff_le_add,max_le_iff]
  constructor
  · exact (le_max_left _ _).trans (le_add_of_nonneg_left (sub_nonneg.mpr h))
  exact le_trans (sub_le_iff_le_add.mp e) (add_le_add le_rfl (le_max_right _ _))

/-- Between any two points, the slope lies in [−k,0]. -/
def Tracks (s : Segment) (k : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x⦄, x ∈ s.points → ∀ ⦃y⦄, y ∈ s.points → x ≤ y →
    f x - f y ∈ Icc (0 : ℝ) (k * (y-x))

theorem keeps {f : ℝ → ℝ} (hk : 0 ≤ k) (hf : s.Tracks k f) (ht : t ∈ s.points)
    (hx : x ∈ s.points) (fix : f x = x) : x ∈ (s.shrink k t (f t)).points := by
  have pos := add_pos_of_pos_of_nonneg zero_lt_one hk
  change min (s.clip (f t)) (intercept k t (s.clip (f t))) ≤ x ∧
    x ≤ max (s.clip (f t)) (intercept k t (s.clip (f t)))
  rcases le_total x t with l|l
  · have a := hf hx ht l
    have b := s.clip_le (sub_nonneg.mp a.1)
    rw [fix,clip_eq hx] at b
    refine ⟨min_le_of_left_le (sub_nonneg.mp b.1),le_max_of_le_right ?_⟩
    rw [intercept,le_sub_comm,div_le_iff₀ pos]
    rw [fix] at a
    linarith only [a.2,b.2]
  have a := hf ht hx l
  have b := s.clip_le (sub_nonneg.mp a.1)
  rw [fix,clip_eq hx] at b
  refine ⟨min_le_of_right_le ?_,le_max_of_le_left (sub_nonneg.mp b.1)⟩
  rw [intercept,sub_le_comm,le_div_iff₀ pos]
  rw [fix] at a
  linarith only [a.2,b.2]

theorem intercept_mem (hk : 0 ≤ k) (ht : t ∈ s.points) (hy : y ∈ s.points) :
    intercept k t y ∈ s.points := by
  have pos := add_pos_of_pos_of_nonneg zero_lt_one hk
  rw [intercept,points,mem_Icc,le_sub_comm,sub_le_comm,div_le_iff₀ pos,le_div_iff₀ pos]
  exact ⟨by linarith only [hy.1,mul_le_mul_of_nonneg_right ht.1 hk],
    by linarith only [hy.2,mul_le_mul_of_nonneg_right ht.2 hk]⟩

theorem nested (hk : 0 ≤ k) (ht : t ∈ s.points) (y : ℝ) :
    s.lo ≤ (s.shrink k t y).lo ∧ (s.shrink k t y).hi ≤ s.hi := by
  have a := clip_mem (ht.1.trans ht.2) y
  have b := intercept_mem hk ht a
  exact ⟨le_min a.1 b.1,max_le a.2 b.2⟩

theorem length (s : Segment) (hk : 0 ≤ k) (t y : ℝ) :
    (s.shrink k t y).width = k/(1+k) * |s.clip y-t| := by
  have p := add_pos_of_pos_of_nonneg zero_lt_one hk
  have e : s.clip y - intercept k t (s.clip y) = k/(1+k) * (s.clip y-t) := by
    unfold intercept
    field_simp
    ring
  change max (s.clip y) _ - min (s.clip y) _ = _
  rw [max_sub_min_eq_abs',e,abs_mul,abs_of_nonneg (div_nonneg hk p.le)]

/-- One midpoint query shrinks the interval by a factor of at most
k / (2(1+k)), including when its answer lies outside the interval. -/
theorem half (h : s.lo ≤ s.hi) (hk : 0 ≤ k) (y : ℝ) :
    (s.shrink k s.center y).width ≤ k/(1+k) * (s.width/2) := by
  have a := clip_mem h y
  rw [length s hk]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hk (by positivity))
  rw [abs_le,center,width]
  constructor <;> linarith only [a.1,a.2]

/-- Given the slope information and one evaluation at t, how far
apart could two compatible fixed points be? -/
def Resolves (s : Segment) (k t d : ℝ) : Prop :=
  ∀ ⦃f g : ℝ → ℝ⦄, s.Tracks k f → s.Tracks k g → f t = g t →
    ∀ ⦃x y⦄, x ∈ s.points → y ∈ s.points → f x = x → g y = y → |x-y| ≤ d

theorem resolves_center (h : s.lo ≤ s.hi) (hk : 0 ≤ k) :
    s.Resolves k s.center (k/(1+k) * (s.width/2)) := by
  intro f g hf hg e x y hx hy fx gy
  have a := keeps hk hf (center_mem h) hx fx
  have b := keeps hk hg (center_mem h) hy gy
  rw [← e] at b
  apply le_trans _ (half h hk (f s.center))
  rw [abs_le,width]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

/-- A constant function and a line of slope −k give the same
reply at t. Their fixed points are the two proposed endpoints. -/
theorem unavoidable {d : ℝ} (hk : 0 ≤ k) (ht : t ∈ s.points)
    (b : s.Resolves k t d) (hy : y ∈ s.points) : (s.shrink k t y).width ≤ d := by
  have p := add_pos_of_pos_of_nonneg zero_lt_one hk
  let f := fun _ : ℝ => y
  let g := fun x : ℝ => y + k * (t-x)
  have a : s.Tracks k f := by
    intro x _ z _ l
    simp only [f,sub_self]
    exact ⟨le_rfl,mul_nonneg hk (sub_nonneg.mpr l)⟩
  have c : s.Tracks k g := by
    intro x _ z _ l
    have e : g x - g z = k * (z-x) := by unfold g; ring
    rw [e]
    exact ⟨mul_nonneg hk (sub_nonneg.mpr l),le_rfl⟩
  have eq : g (intercept k t y) = intercept k t y := by
    unfold g intercept
    field_simp
    ring
  have r := b a c (by simp [f,g]) hy (intercept_mem hk ht hy) rfl eq
  change max (s.clip y) _ - min (s.clip y) _ ≤ d
  rwa [max_sub_min_eq_abs',clip_eq hy]

/-- The midpoint gives the least uniform uncertainty obtainable from
one evaluation with just the secant bounds and an enclosing interval. -/
theorem best_center (h : s.lo ≤ s.hi) (hk : 0 ≤ k) :
    IsLeast {d : ℝ | ∃ t ∈ s.points, s.Resolves k t d} (k/(1+k) * (s.width/2)) := by
  refine ⟨⟨s.center,center_mem h,resolves_center h hk⟩,?_⟩
  rintro d ⟨t,ht,b⟩
  have l : s.lo ∈ s.points := ⟨le_rfl,h⟩
  have r : s.hi ∈ s.points := ⟨h,le_rfl⟩
  have a := unavoidable hk ht b l
  have c := unavoidable hk ht b r
  rw [length s hk,clip_eq l,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht.1)] at a
  rw [length s hk,clip_eq r,abs_of_nonneg (sub_nonneg.mpr ht.2)] at c
  unfold width
  linarith only [a,c]

end Segment

end Rati.Condensation.NoisyParity.Masks.Priority.Budget
