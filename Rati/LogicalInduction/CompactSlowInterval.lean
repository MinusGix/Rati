/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSlowGrid
import Rati.LogicalInduction.UniversalLookahead

/-!
# Solvency and resolution on a shrinking interval

One affine function on the normalized interval describes the
entire book. Every permitted quote lies in the middle half.
The origin would be safe at all dates if quotes were unrestricted.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Slow

open BooleanFrontier
open Universal

variable {n b t : ℕ} {p : Unit → ℚ} {a : Gamble Unit ℚ}

def slope (b : ℕ) (a : Gamble Unit ℚ) := a.2 () * radius b

theorem unit_value (p : Unit → ℚ) (q : Portfolio Unit ℚ) :
    Universal.value p q = q () * p () := by
  have eq : q = Finsupp.single () (q ()) := by apply Finsupp.ext; rintro ⟨⟩; simp
  exact (congrArg (Universal.value p) eq).trans (Universal.value_single ..)

theorem affine (a p b) :
    BooleanFrontier.value a p = a.1 + slope b a * coord b p := by
  change a.1 + Universal.value p a.2 = _
  rw [unit_value, slope, coord]
  have pos := radius_pos b
  field_simp

theorem at_point (a b x) :
    BooleanFrontier.value a (point b x) = a.1 + slope b a * x := by
  rw [affine a _ b, read_point]

theorem coord_payoff {w} (hw : w ∈ worlds.atDay n) : |coord (block n) (payoff w)| ≤ 1 := by
  rw [coord, payoff, abs_div, abs_of_pos (radius_pos _), div_le_iff₀ (radius_pos _), one_mul]
  exact hw

theorem solvent (ok : Barrier.Solvent worlds payoff n a) :
    |slope (block n) a| ≤ a.1 := by
  have test (x : ℚ) (h : |x| = 1) : 0 ≤ a.1 + slope (block n) a * x := by
    rw [← at_point]
    apply ok (x * radius (block n))
    change |x * radius (block n)| ≤ radius (block n)
    rw [abs_mul, h, abs_of_pos (radius_pos _), one_mul]
  have left := test (-1) (by norm_num)
  have right := test 1 (by norm_num)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cost (ok : Barrier.Solvent worlds payoff n a)
    (near : |coord (block n) p| ≤ 1 / 2) : a.1 ≤ 2 * BooleanFrontier.value a p := by
  have bound := mul_le_mul (solvent ok) near (abs_nonneg _) ((abs_nonneg _).trans (solvent ok))
  rw [← abs_mul] at bound
  rw [affine a _ (block n)]
  linarith only [(abs_le.mp bound).1]

theorem centered (near : |coord (block n) p| ≤ 1 / 2) :
    Centered (worlds.atDay n) payoff p 3 := by
  apply centered_iff.mpr
  intro a ok w hw
  have bound := mul_le_mul (solvent (n := n) ok) (coord_payoff hw)
    (abs_nonneg _) ((abs_nonneg _).trans (solvent ok))
  rw [← abs_mul] at bound
  rw [affine a _ (block n)]
  linarith only [(abs_le.mp bound).2, cost ok near]

theorem interior : Barrier.Interior worlds payoff menus 3 :=
  ⟨fun n => ⟨0, present n⟩, by norm_num, fun _ _ h => centered h.1⟩

theorem origin (n) : Centered (worlds.atDay n) payoff 0 3 := centered (by simp [coord])

theorem reference : IsLogicalInductorStream worlds payoff Set.univ 0 := by
  apply constant_iff.mpr
  exact ⟨fun n => (origin n).finiteUpside, 0, 3, fun n _ => origin n⟩

theorem resolves : UniformlyResolves worlds payoff := by
  intro i ε pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1 / 2 : ℚ) < 1)
  let b := block i + (k + 1)
  have le : block i + 1 ≤ b := by unfold b; omega
  have factor : radius b ≤ radius (block i) * ε := by
    unfold radius b
    rw [pow_add]
    have le' : (1 / 2 : ℚ)^(k + 1) ≤ (1 / 2 : ℚ)^k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_left (le'.trans hk.le) (by positivity)
  have earlier (w) (hw : w ∈ worlds.atDay (start b)) : w / ε ∈ worlds.atDay i := by
    change |w| ≤ radius (block (start b)) at hw
    rw [at_start] at hw
    change |w / ε| ≤ radius (block i)
    rw [abs_div, abs_of_pos pos, div_le_iff₀ pos]
    exact hw.trans factor
  refine ⟨start b, (before i).le.trans (increasing.monotone le), ?_⟩
  intro q wide w hw v hv
  have h := wide _ (earlier w hw) _ (earlier v hv)
  simp only [unit_value, payoff] at h ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_le_iff₀ pos, one_mul] at h
  exact h

end Slow

end Rati.LogicalInduction.Compact
