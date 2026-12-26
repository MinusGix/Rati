/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagRefined
import Rati.Condensation.ParityFlagEquality

/-!
# Exact support at the silent tangent

If every collision has been assigned, both flags can occur together
only on agreeing bits. With no stray announcements the flag union
then has just the required probability. Positivity gives equality in
every cell of the table.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)

theorem inside_pos {i : I} (hi : θ ≤ F.E.freq i) : 0 < F.restrict i := by
  change 0 < F.T.x.marginal.p i * mark F.E θ i / F.x
  rw [mark,ite_eq_left hi,mul_one]
  exact div_pos (F.T.x.marginal.pos i) F.left

theorem on_box {f : I → J → ℝ} (nn : ∀ i j, 0 ≤ f i j) (h : F.box f = 0)
    {i : I} {j : J} (a : θ ≤ F.E.freq i) (b : θ ≤ F.E.swap.freq j) : f i j = 0 := by
  have e := (mul_eq_zero.mp h).resolve_left (mul_pos F.left F.right).ne'
  have z := expect_zero F.restrict (f := fun i => F.swap.restrict.expect (f i))
    (fun i => mean_nonneg _ (nn i)) e (F.inside_pos a)
  exact expect_zero F.swap.restrict (nn i) z (F.swap.inside_pos b)

theorem together (bill : F.billed = 0) (miss : F.missed = 0)
    {i : I} {j : J} (a : θ ≤ F.E.freq i) (b : θ ≤ F.E.swap.freq j) :
    F.asks i j = 0 ∧ F.swap.asks j i = 1 ∧ F.hit i j := by
  have l := F.on_box (f := F.asks) (fun i j => (F.asks_mem i j).1) bill a b
  have r := F.on_box (f := F.neither) (fun i j => (F.neither_mem i j).1) miss a b
  rw [neither,l,sub_zero,one_mul,sub_eq_zero] at r
  exact ⟨l,r.symm,(F.swap_hit _ _).mp ((F.swap.asks_one _ _).mp r.symm).1⟩

def flag (i : I) := decide (θ ≤ F.E.freq i)
def active (i : I) (j : J) := F.flag i || F.swap.flag j

theorem flag_true (i : I) : F.flag i = true ↔ θ ≤ F.E.freq i := decide_eq_true_iff

def union (w : I × J) := mark F.E θ w.1 + mark F.E.swap θ w.2 -
  correction F.E θ (2 * (1 - n.p)) w

theorem union_mean :
    F.E.P.expect F.union = F.x + F.y - 2 * (1 - n.p) * F.x * F.y := by
  unfold union
  simp only [ProbDist.expect_sub,ProbDist.expect_add,F.E.mean_fst,F.E.mean_snd,
    mean_correction]
  rw [show F.E.y = F.E.swap.x from rfl]
  unfold x y width
  ring

private theorem union_cell (bill : F.billed = 0) (miss : F.missed = 0) (w : I × J) :
    F.union w = if F.active w.1 w.2 then 1 else 0 := by
  have e : F.active w.1 w.2 = true ↔ θ ≤ F.E.freq w.1 ∨ θ ≤ F.E.swap.freq w.2 := by
    simp only [active,Bool.or_eq_true,flag_true]
    rfl
  simp only [union,correction,mark,e]
  by_cases a : θ ≤ F.E.freq w.1
  · by_cases b : θ ≤ F.E.swap.freq w.2
    · have c := (F.together bill miss a b).2.2.2
      have r : F.E.ratio w = 2 * (1 - n.p) := by simp [RareEvent.ratio,Masks.cell,c]; ring
      have p := F.E.ratio_pos w
      rw [← r,div_self p.ne']
      simp [a,b]
    simp [a,b]
  simp [a]

/-- Exact support, with no frequency cutoff on unmarked rows beyond
the definition of the two flags. -/
theorem active_exact (bill : F.billed = 0) (miss : F.missed = 0) (none : F.stray = 0)
    (mass : F.E.mass = F.x + F.y - 2 * (1 - n.p) * F.x * F.y) (i : I) (j : J) :
    F.E.d (i, j) = if F.active i j then 1 else 0 := by
  have le (w : I × J) : F.E.d w ≤ F.union w := by
    rw [F.union_cell bill miss]
    split
    · exact (F.E.d_mem w).2
    next h =>
      have g : ¬ θ ≤ F.E.freq w.1 ∧ ¬ θ ≤ F.E.swap.freq w.2 := by
        simp only [active,Bool.or_eq_true,flag_true,not_or] at h
        exact h
      have k := expect_zero F.E.P F.outside_nn none (F.T.law.pos w)
      simpa [outside,mark,g.1,g.2] using k.le
  have e := expect_tight F.E.P le (by rw [F.union_mean,← mass]; exact le_rfl)
    (F.T.law.pos (i, j))
  rw [F.union_cell bill miss] at e
  exact e

theorem full (exactly : ∀ i j, F.E.d (i, j) = if F.active i j then 1 else 0)
    (i : I) (hi : θ ≤ F.E.freq i) : F.E.freq i = 1 := by
  rw [RareEvent.freq]
  simp only [exactly,active,(F.flag_true _).mpr hi,Bool.true_or,↓reduceIte,ProbDist.expect_const]

theorem active_swap (exactly : ∀ i j, F.E.d (i, j) = if F.active i j then 1 else 0)
    (j : J) (i : I) : F.swap.E.d (j,i) = if F.swap.active j i then 1 else 0 := by
  change F.E.d (i, j) = if F.swap.flag j || F.flag i then 1 else 0
  rw [Bool.or_comm]
  exact exactly i j

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
