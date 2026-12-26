/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventGrid
import Rati.Condensation.ParityParallelCode
import Rati.Condensation.ParityParallelEnvelope

/-!
# Restricting separate encoders to prescribed probability grids
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V} {d e : ℕ} {q r l j : ℝ}

/-- Even when the two bit slices overlap in the mask, their total
width (up to one) is available as a *single* mask event. -/
theorem Width.event (g : EventGrid μ d) (w : Width (Axis.ofMask μ) q) :
    Weak.HasEvent μ q := by
  obtain ⟨h,u,rfl⟩ := w
  rw [width,rate_ofMask,rate_ofMask] at h ⊢
  exact g.add ⟨_,rfl⟩ ⟨_,rfl⟩ h

theorem grid_reduce (g : EventGrid μ d) (h : EventGrid ν e) {z} (ok : z ∈ available n μ ν) :
    ∃ q, Weak.HasEvent μ q ∧ ∃ r, Weak.HasEvent ν r ∧ markCosts n q r ≤ z := by
  obtain ⟨c,le⟩ := code_le ok
  obtain ⟨q,a,r,b,low⟩ := reduce_widths n (Axis.ofMask μ) (Axis.ofMask ν) c.1 c.2
  exact ⟨_,a.event g,_,b.event h,low.trans le⟩

theorem grid_iff (g : EventGrid μ d) (h : EventGrid ν e) {t : ℝ × ℝ × ℝ} :
    (∃ z ∈ available n μ ν, z ≤ t) ↔
      ∃ i j : ℕ, i ≤ d ∧ j ≤ e ∧ markCosts n (i / (d : ℝ)) (j / (e : ℝ)) ≤ t := by
  constructor
  · rintro ⟨z,ok,le⟩
    obtain ⟨q,a,r,b,low⟩ := grid_reduce g h ok
    obtain ⟨i,hi,rfl⟩ := (g.2 _).mp a
    obtain ⟨j,hj,rfl⟩ := (h.2 _).mp b
    exact ⟨i,j,hi,hj,low.trans le⟩
  rintro ⟨i,j,hi,hj,le⟩
  exact ⟨_,marks n ((g.2 _).mpr ⟨i,hi,rfl⟩) ((h.2 _).mpr ⟨j,hj,rfl⟩),le⟩

/-- Round a mark probability down to the grid with spacing 1/d. -/
def down (d : ℕ) (q : ℝ) := ⌊q*d⌋₊ / (d : ℝ)

def up (d : ℕ) (q : ℝ) := ⌈q*d⌉₊ / (d : ℝ)

theorem down_spec (g : EventGrid μ d) (hq : q ∈ Icc (0 : ℝ) 1) :
    IsGreatest {x | Weak.HasEvent μ x ∧ x ≤ q} (down d q) := by
  have p : 0 < (d : ℝ) := by exact_mod_cast g.1
  have a := mul_nonneg hq.1 p.le
  have b := Nat.floor_le a
  refine ⟨⟨(g.2 _).mpr ⟨_,?_,rfl⟩,(div_le_iff₀ p).mpr b⟩,?_⟩
  · exact_mod_cast b.trans (mul_le_of_le_one_left p.le hq.2)
  rintro x ⟨m,le⟩
  obtain ⟨k,_,rfl⟩ := (g.2 _).mp m
  exact (div_le_div_iff_of_pos_right p).mpr
    (Nat.cast_le.mpr ((Nat.le_floor_iff a).mpr ((div_le_iff₀ p).mp le)))

theorem up_spec (g : EventGrid μ d) (hq : q ∈ Icc (0 : ℝ) 1) :
    IsLeast {x | Weak.HasEvent μ x ∧ q ≤ x} (up d q) := by
  have p : 0 < (d : ℝ) := by exact_mod_cast g.1
  refine ⟨⟨(g.2 _).mpr ⟨_,Nat.ceil_le.mpr (mul_le_of_le_one_left p.le hq.2),rfl⟩,
    (le_div_iff₀ p).mpr (Nat.le_ceil _)⟩,?_⟩
  rintro x ⟨m,le⟩
  obtain ⟨k,_,rfl⟩ := (g.2 _).mp m
  exact (div_le_div_iff_of_pos_right p).mpr
    (Nat.cast_le.mpr (Nat.ceil_le.mpr ((le_div_iff₀ p).mp le)))

/-- Largest affordable mark. Rounding preserves feasibility even though
the price need not rise on the whole unit interval. -/
theorem grid_greatest (n : Noise) (g : EventGrid μ d) (hl : 0 ≤ l) :
    IsGreatest {x | Weak.HasEvent μ x ∧ side n.p x ≤ l} (down d (firstMark n l)) := by
  have a := first_greatest n hl
  have b := down_spec g a.1.1
  refine ⟨⟨b.1.1,?_⟩,?_⟩
  · rcases lt_or_ge l (binEntropy n.p) with lt|hi
    · rcases b.1.2.eq_or_lt with e|k
      · rw [e]
        exact a.1.2
      have hi := left_rise n zero_le_one (event_bounds b.1.1).1 a.1.1.2 k
      rw [left_zero,left_zero,left_zero,side_one] at hi
      exact (hi (.inr (a.1.2.trans_lt lt))).le.trans a.1.2
    have h := (event_bounds b.1.1).2.antisymm (b.2 (show (1 : ℝ) ∈ _ from
      ⟨Weak.HasEvent.full μ,(first_full n hi).ge⟩))
    rwa [h,side_one]
  rintro x ⟨m,le⟩
  exact b.2 (show x ∈ _ from ⟨m,a.2 (show x ∈ _ from ⟨event_bounds m,le⟩)⟩)

/-- Prescribed laws, unequal grid sizes, and unequal singleton budgets. -/
theorem grid_floor (g : EventGrid μ d) (h : EventGrid ν e) :
    (∃ z ∈ available n μ ν, z ≤ (l,r,j)) ↔ 0 ≤ l ∧ 0 ≤ r ∧
      joint n.p (down d (firstMark n r)) (down e (firstMark n l)) ≤ j := by
  constructor
  · rintro ⟨z,ok,le⟩
    obtain ⟨x,a,y,b,c⟩ := grid_reduce g h ok
    have k := c.trans le
    have hl := (side_nn n (event_bounds b)).trans k.1
    have hr := (side_nn n (event_bounds a)).trans k.2.1
    have u := grid_greatest n g hr
    have v := grid_greatest n h hl
    exact ⟨hl,hr,(joint_anti n (u.2 (show x ∈ _ from ⟨a,k.2.1⟩)) (event_bounds u.1.1).2
      (v.2 (show y ∈ _ from ⟨b,k.1⟩)) (event_bounds v.1.1).2).trans k.2.2⟩
  rintro ⟨hl,hr,le⟩
  have u := (grid_greatest n g hr).1
  have v := (grid_greatest n h hl).1
  exact ⟨_,marks n u.1 v.1,v.2,u.2,le⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
