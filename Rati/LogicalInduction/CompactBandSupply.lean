/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandMixture
import Rati.LogicalInduction.CompactBandSchedule
import Rati.LogicalInduction.CompactBandObstruction
import Rati.LogicalInduction.CompactUniformReprice

/-!
# One market for all members of an adaptive family

First satisfy the restrictions on unresolved claims at all
sufficiently late dates. An interval cover provides a schedule of
mixtures. Then restore the other cells, charging only a summable
amount on settled claims. All choices retain finite observation
of the input for each whole row.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Band

open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal)
open OpenFrontier Universal.Effective
open Adaptive (Policy)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)
variable {D : Prices} {A : Set ℚ} {P : Path} {u : Bits}
  {k i n : ℕ} {c : ℚ}
open Universal (FiniteCost)
variable {M : ℕ → Set ℚ} {a : ℕ → ℚ} {l r : ℚ}
open Uniform (Supplies Screen)
variable {C V : Type*} {m : ℕ}

def UnitMenus (D : Prices) := ∀ n j, ∀ p ∈ D n j, 0 ≤ p ∧ p ≤ 1

def active (m : ℕ) (n j : ℕ) := m ≤ n ∧ n ≤ j

instance (m n j : ℕ) : Decidable (active m n j) := by unfold active; infer_instance

def openPart (D : Prices) (m : ℕ) : Prices :=
  fun n j => if active m n j then D n j else Set.univ

theorem Room.late (room : Room D) (k : ℕ) :
    ∃ m ≥ k, Supplies C V bits bitPayoff (openPart D m) := by
  obtain ⟨c, pos, le, a, cost, dense⟩ := room
  obtain ⟨z, small, start, pay⟩ := schedule cost (half_pos pos)
  let m := max k start
  let f (n j : ℕ) := if active m n j then ∑ t ∈ Ico n (j+1), a t else 0
  refine ⟨m, le_max_left .., supply_of_mixture (f := f) pos le unit reference small
    (fun n j => ?_) (fun n j => ?_) (fun n j => ?_)⟩
  · unfold f
    split
    · exact sum_nonneg fun t _ => cost.1 t
    exact le_rfl
  · unfold f
    split
    · next h => exact pay n ((le_max_right ..).trans h.1) j h.2
    rw [mul_zero]
    exact (z.book n).nonneg (fun w live =>
      sub_nonneg.mpr (unit w (bits.anti (Nat.zero_le n) live) j).2)
  unfold openPart f
  split
  · next h => exact dense n j h.2
  intro l r _ gap _
  obtain ⟨q, left, right⟩ := exists_between gap
  exact ⟨1 - q, Set.mem_univ _, by simpa, by simpa⟩

theorem Viable.supply (ok : Viable D) (prices : UnitMenus D) :
    Supplies C V bits bitPayoff D := by
  obtain ⟨nonempty, room, k, known⟩ := ok
  obtain ⟨m, after, raw⟩ := room.late (C := C) (V := V) k
  have choosePrice (n j t : ℕ) : ∃ p ∈ D n j,
      m ≤ n → j < n → |1 - p| ≤ 1 / ((t : ℚ) + 1) := by
    by_cases settled : m ≤ n ∧ j < n
    · obtain ⟨p, fit, near⟩ := known n (after.trans settled.1) j settled.2
        (1 / ((t : ℚ) + 1)) (by positivity)
      exact ⟨p, fit, fun _ _ => near⟩
    obtain ⟨p, fit⟩ := nonempty n j
    exact ⟨p, fit, fun hn hj => (settled ⟨hn, hj⟩).elim⟩
  choose p fit close using choosePrice
  let s : Screen ℕ := ⟨fun n j => decide (¬ active m n j), p⟩
  have precise : s.Accurate bits bitPayoff m := by
    intro n late j replaced t w live
    have old : j < n := lt_of_not_ge (fun openNow =>
      of_decide_eq_true replaced ⟨late, openNow⟩)
    rw [bitPayoff, ite_eq_left (live _ old)]
    exact close n j t late old
  apply precise.supply unit (fun n j _ t =>
    ⟨fit n j t, prices n j _ (fit n j t)⟩) _ raw
  intro n j keep
  have yes : active m n j := by simpa [s] using keep
  rw [openPart, ite_eq_left yes]

end Band

end Rati.LogicalInduction.Compact
