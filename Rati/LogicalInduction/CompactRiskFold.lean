/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskSolve
import Rati.LogicalInduction.CompactBandFold

/-!
# Allowing all rational prices

A single open cell is a feasible one-share position. Hence the
tail bound forces each sufficiently late open cell to admit a
unit price. A claim already known to pay one may instead approach
one from above. Reflection converts it to the same unit problem.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open Uniform (Selects Supplies)
open Band (inside close reflect)
open Moving (QuoteMap)
variable {C V : Type*} {k : ℕ} {b : ℕ → Φ → ℚ}

theorem Cheap.usable (h : Cube W eval) (cheap : Cheap W eval D) (k : ℕ) :
    ∃ m ≥ k, ∀ n ≥ m, ∀ j, Open W eval (n, j) → (inside (D n j) 1).Nonempty := by
  classical
  obtain ⟨c, pos, le, tail⟩ := cheap
  obtain ⟨t, cap⟩ := tail (c / 4) (by positivity)
  refine ⟨max k t, le_max_left .., fun n late j fresh => ?_⟩
  by_contra empty
  have hole : Hole (D n j) c (c / 2) := by
    refine ⟨3 * c / 4, by positivity, by linarith, by linarith, fun p fits lo => ?_⟩
    by_contra! hi
    exact empty ⟨p, ⟨by linarith, by linarith⟩, by simpa⟩
  have one := cap {(n, j)} (fun _ => 1) (fun _ => c / 2) (by
    refine ⟨⟨fun _ _ => zero_le_one, fun d w live => ?_⟩, ?_⟩
    · rw [sum_singleton, one_mul, loss]
      split
      · exact sub_le_self _ (h.unit w (W.anti (Nat.zero_le _) live) _).1
      exact zero_le_one
    intro i mem
    rw [mem_singleton.mp mem]
    exact ⟨(le_max_right k t).trans late, fresh, hole⟩)
  rw [sum_singleton, one_mul] at one
  linarith

def folded (D : ℕ → Φ → Set ℚ) (b : ℕ → Φ → ℚ) :=
  fun n j => inside (D n j) (b n j)

theorem Hole.original {l : ℚ} (hole : Hole (inside A 1) c l) (le : c ≤ 1) : Hole A c l := by
  obtain ⟨r, pos, gap, hi, avoid⟩ := hole
  refine ⟨r, pos, gap, hi, fun p fit left => ?_⟩
  by_contra! right
  exact right.not_ge (avoid p ⟨⟨by linarith, by linarith⟩, by simpa⟩ left)

theorem Cheap.fold (cheap : Cheap W eval D)
    (same : ∀ n ≥ m, ∀ j, Open W eval (n, j) → b n j = 1) : Cheap W eval (folded D b) := by
  obtain ⟨c, pos, le, tail⟩ := cheap
  refine ⟨c, pos, le, fun ε ep => ?_⟩
  obtain ⟨k, bound⟩ := tail ε ep
  refine ⟨max k m, fun S x d good => bound S x d ⟨good.1, fun i mem => ?_⟩⟩
  obtain ⟨late, openNow, hole⟩ := good.2 i mem
  obtain ⟨hk, hm⟩ := max_le_iff.mp late
  rw [folded, same _ hm _ openNow] at hole
  exact ⟨hk, openNow, hole.original le⟩

theorem Known.excludes {i} (known : Known W eval i) (fresh : Open W eval i) : False := by
  exact fresh known

theorem Viable.fold (h : Cube W eval) (ok : Viable W eval D) :
    ∃ m b, Viable W eval (folded D b) ∧
      ∀ n ≥ m, ∀ j, Open W eval (n, j) → b n j = 1 := by
  obtain ⟨nonempty, ⟨k, precise⟩, cheap⟩ := ok
  obtain ⟨m, after, usable⟩ := cheap.usable h k
  have cell (n : ℕ) (j : Φ) : ∃ b, (inside (D n j) b).Nonempty ∧
      (m ≤ n → Known W eval (n, j) → close (inside (D n j) b)) ∧
      (m ≤ n → Open W eval (n, j) → b = 1) := by
    rcases lt_or_ge n m with early | hn
    · obtain ⟨p, fit⟩ := nonempty n j
      refine ⟨1 - p, ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa⟩, ?_, ?_⟩ <;>
        exact fun le => (early.not_ge le).elim
    rcases h.cases (n, j) with old | openNow
    · obtain ⟨v, near⟩ := reflect (precise n (after.trans hn) j old)
      obtain ⟨p, fit, _⟩ := near 1 one_pos
      exact ⟨v, ⟨p, fit⟩, fun _ _ => near, fun _ fresh => (old.excludes fresh).elim⟩
    exact ⟨1, usable n hn j openNow, fun _ yes => (yes.excludes openNow).elim, fun _ _ => rfl⟩
  choose b fit near one using cell
  have same (n) (hn : m ≤ n) (j) (hj : Open W eval (n, j)) := one n j hn hj
  exact ⟨m, b, ⟨fit, ⟨m, fun n hn j hj => near n j hn hj⟩, cheap.fold same⟩, same⟩

theorem Viable.select (h : Cube W eval) (ok : Viable W eval D) : Selects C V W eval D := by
  obtain ⟨m, b, good, openNow⟩ := ok.fold h
  let f : QuoteMap Φ Φ := ⟨fun _ j => j, b⟩
  have unit : UnitMenus (folded D b) := fun _ _ _ fit => fit.1
  apply Uniform.Supplies.relabel (m := m) f h.bounded _ _ (good.supply h unit)
  · intro n late w live j
    change eval w j = 1 - b n j * (1 - eval w j)
    rcases h.cases (n, j) with old | current
    · simp [show eval w j = 1 from old w live]
    simp [openNow n late j current]
  exact fun _ fit n j => (fit n j).2

end Risk

end Rati.LogicalInduction.Compact
