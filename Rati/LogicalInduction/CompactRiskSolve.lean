/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskPrecision
import Rati.LogicalInduction.CompactRiskCover
import Rati.LogicalInduction.CompactUniformReprice

/-!
# From joint loss bounds to selection of a common market

Protect the weighted policies on the hidden market. A putative
exploit would survive the passage to auxiliary copies, substitution
of the affine expressions, and comparison with finite schedules.
The choices made along the way preserve local observation of each
policy description.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open AdaptiveGraded GradedClaims
open Load (Schedule)
open Uniform (Recode Described Supplies)

variable {a : ℕ → ℚ} {C V : Type*} {i k : ℕ}
  {X Y : Market (ℕ × Φ) ℚ} {e : (C → V) → ℕ → Policy Φ}

theorem Table.row_read (T : Table W eval D c a) (visible : Described e)
    {P : (C → V) → Market (ℕ × Φ) ℚ} (rows : ∀ n, Reads fun u => P u n) (n : ℕ) :
    Reads fun u => readout (e u) (T.compiler.market (P u)) n := by
  have seen (k : ℕ) : Reads fun u => T.compiler.market (P u) k :=
    (rows k).map fun q j => T.change k j (q j)
  exact (Uniform.decode_read visible (n+1)
    (H := fun u i => T.compiler.market (P u) i.val) fun i => seen _).map (fun p => p n)

theorem Cube.bounded (h : Cube W eval) (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
  ⟨1, fun w live => (abs_of_nonneg (h.unit w live j).1).trans_le (h.unit w live j).2⟩

theorem Table.solve (T : Table W eval D c a) (h : Cube W eval) (pos : 0 < c)
    (le : c ≤ 1) (cost : FiniteCost a) : Supplies C V W eval D := by
  intro e visible
  obtain ⟨F, prev, works⟩ := transfer cost h.copy.bounded T.causal
  have read := Uniform.reduce_read (copy eval) T.compiler.market prev
    (T.compiler.described (Uniform.route_read visible))
  obtain ⟨X, rows, unit, fit, safe⟩ := T.supply h pos le _ read
  let Y (u) := T.compiler.market (X u)
  have prices (u) : Reader.UnitPrices (Y u) := T.unit h le (unit u)
  refine ⟨fun u => readout (e u) (Y u), T.row_read visible rows,
    fun u => readout_unit (e u) (Y u) (prices u), fun u n j => ?_,
    fun u => protects_iff.mpr fun i win => ?_⟩
  · change readout (e u) (Y u) n j ∈ D n j
    rw [readout_eq]
    exact fit u n (_, j)
  have problem := Routing.exploit (e u) (Y u) h (prices u) win
  have near := T.tracks h le (unit u) (e u) i
  apply protects_iff.mp (safe u) i
  apply works _ (X u)
  · rw [Recode.replay]
    exact near
  rw [Recode.replay]
  exact problem

theorem Cheap.supply (h : Cube W eval) (cheap : Cheap W eval D) (k : ℕ) :
    ∃ m ≥ k, Supplies C V W eval (tailMenus W eval D m) := by
  obtain ⟨c, pos, le, m, a, cost, cover⟩ := cheap.covered h
  obtain ⟨T⟩ := cover.table h le
  refine ⟨max m k, le_max_right .., fun e visible => ?_⟩
  obtain ⟨P, read, unit, fit, safe⟩ := T.solve h pos le cost e visible
  exact ⟨P, read, unit, fun u n j hn => fit u n j ((le_max_left ..).trans hn), safe⟩

def UnitMenus (D : ℕ → Φ → Set ℚ) := ∀ n j, ∀ p ∈ D n j, 0 ≤ p ∧ p ≤ 1

theorem Viable.supply (h : Cube W eval) (ok : Viable W eval D) (prices : UnitMenus D) :
    Supplies C V W eval D := by
  classical
  obtain ⟨nonempty, ⟨k, precise⟩, cheap⟩ := ok
  obtain ⟨m, late, supply⟩ := cheap.supply (C := C) (V := V) h k
  have pick (n : ℕ) (j : Φ) (t : ℕ) : ∃ p ∈ D n j,
      m ≤ n → Known W eval (n, j) → |1 - p| ≤ 1 / ((t : ℚ) + 1) := by
    by_cases know : m ≤ n ∧ Known W eval (n, j)
    · obtain ⟨p, fit, near⟩ := precise n (late.trans know.1) j know.2 _ (by positivity :
        0 < 1 / ((t : ℚ) + 1))
      exact ⟨p, fit, fun _ _ => near⟩
    obtain ⟨p, fit⟩ := nonempty n j
    exact ⟨p, fit, fun reached yes => (know ⟨reached, yes⟩).elim⟩
  choose p fit near using pick
  let s : Uniform.Screen Φ :=
    ⟨fun n j => decide (¬ (m ≤ n ∧ Open W eval (n, j))), p⟩
  have accurate : s.Accurate W eval m := by
    intro n hn j replaced t w live
    have old := (h.cases (n, j)).resolve_right fun fresh =>
      of_decide_eq_true replaced ⟨hn, fresh⟩
    rw [show eval w j = 1 from old w live]
    exact near n j t hn old
  apply accurate.supply h.unit (fun n j _ t =>
    ⟨fit n j t, prices n j _ (fit n j t)⟩) _ supply
  intro n j keep _ hm
  have yes : m ≤ n ∧ Open W eval (n, j) := by simpa [s] using keep
  exact hm yes.1 yes.2

end Risk

end Rati.LogicalInduction.Compact
