/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSlowClock
import Rati.LogicalInduction.CompactPanelGrid
import Mathlib.Data.Int.Interval

/-!
# Alternating finite menus for a single claim

On successive dates within a block the normalized price lies on
alternate halves of a mesh. Uncertainty is constant in the block,
so the forced price changes are measured against the same spread.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slow

open BooleanFrontier
open Universal

variable {n b t : ℕ} {p : Unit → ℚ} {a : Gamble Unit ℚ}

def worlds : WorldStream ℚ where
  atDay n := {w | |w| ≤ radius (block n)}
  anti := by
    intro m n le w hw
    exact LE.le.trans hw (pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2)
      (by norm_num) (blocks le))

def payoff (w : ℚ) (_ : Unit) := w

theorem present (n) : 0 ∈ worlds.atDay n := by
  change |(0 : ℚ)| ≤ radius (block n)
  rw [abs_zero]
  exact (radius_pos _).le

def mesh (b : ℕ) : ℚ := 1 / scale b ^ 2

theorem mesh_pos (b) : 0 < mesh b := by
  have := scale_pos b
  unfold mesh
  positivity

theorem mesh_le (b) : mesh b ≤ 1 / 4 := by
  have := scale_pos b
  rw [mesh, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith only [scale_min b]

theorem mesh_span (b) : (span b : ℚ) * mesh b = 1 := by
  have h := scale_pos b
  rw [mesh, cast_span, mul_one_div, div_self (by positivity)]

def point (b : ℕ) (x : ℚ) (_ : Unit) := x * radius b
def coord (b : ℕ) (p : Unit → ℚ) := p () / radius b

@[simp] theorem read_point (b x) : coord b (point b x) = x :=
  mul_div_cancel_right₀ _ (radius_pos _).ne'

theorem recover (b p) : point b (coord b p) = p := by
  funext j
  cases j
  exact div_mul_cancel₀ _ (radius_pos _).ne'

def menus (n : ℕ) : Set (Unit → ℚ) :=
  {p | |coord (block n) p| ≤ 1 / 2 ∧
    ∃ j : ℤ, coord (block n) p = j * mesh (block n) ∧ j % 2 = (tick n : ℤ) % 2}

theorem finite (n) : (menus n).Finite := by
  let L : ℤ := span (block n)
  refine ((Set.finite_Icc (-L) L).image
    (fun j : ℤ => point (block n) (j * mesh (block n)))).subset ?_
  rintro p ⟨le, j, eq, _⟩
  refine ⟨j, ?_, by dsimp only; rw [← eq, recover]⟩
  rw [eq] at le
  have bd : |(j : ℚ)| ≤ (L : ℚ) := by
    apply le_of_mul_le_mul_right _ (mesh_pos (block n))
    simp only [abs_mul, abs_of_pos (mesh_pos _)] at le
    simp only [L, Int.cast_natCast, mesh_span]
    exact le.trans (by norm_num)
  change -L ≤ j ∧ j ≤ L
  exact_mod_cast abs_le.mp bd

theorem closed (n) : Panel.Grid (menus n) := Panel.Grid.finite (finite n)

theorem zero (h : tick n = 0) : point (block n) 0 ∈ menus n := by
  simp only [menus, Set.mem_ofPred_eq, read_point]
  exact ⟨by norm_num, 0, by simp [h]⟩

theorem neighbours (hb : block (n + 1) = block n) (ht : tick (n + 1) = tick n + 1)
    (fit : p ∈ menus n) (near : |coord (block n) p| ≤ 1 / 4) :
    point (block n) (coord (block n) p + mesh (block n)) ∈ menus (n + 1) ∧
    point (block n) (coord (block n) p - mesh (block n)) ∈ menus (n + 1) := by
  obtain ⟨_, j, eq, parity⟩ := fit
  simp only [menus, Set.mem_ofPred_eq, hb, read_point]
  obtain ⟨l, u⟩ := abs_le.mp near
  have small := mesh_le (block n)
  have pos := mesh_pos (block n)
  refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, j + 1, ?_, by omega⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, j - 1, ?_, by omega⟩
  · rw [eq]
    push_cast
    ring
  · rw [eq]
    push_cast
    ring

theorem separated {r} (hb : block (n + 1) = block n) (ht : tick (n + 1) = tick n + 1)
    (f : p ∈ menus n) (g : r ∈ menus (n + 1)) :
    mesh (block n) ≤ |coord (block n) r - coord (block n) p| := by
  obtain ⟨_, i, hi, ei⟩ := f
  obtain ⟨_, j, hj, ej⟩ := g
  rw [hb] at hj
  have diff : 1 ≤ |(j : ℚ) - i| := by
    have ne : 1 ≤ |j - i| := le_abs.mpr (by omega)
    exact_mod_cast ne
  rw [hj, hi, ← sub_mul, abs_mul, abs_of_pos (mesh_pos _)]
  exact le_mul_of_one_le_left (mesh_pos _).le diff

end Slow

end Rati.LogicalInduction.Compact
