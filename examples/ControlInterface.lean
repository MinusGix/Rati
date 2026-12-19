/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlCellBound
import Rati.Physics.ControlSeeds

/-!
# Missing observations and missing interventions

One family needs every state at once to refute a proposed sensor.
A pair of machines agrees on the forced interface menu and on all
one-tick seed effects, then disagrees about what a seed can do.
-/

namespace Rati.Physics.Embedded.InterfaceExamples

open ClosedSystem ControlFactors

section Probes

variable {S : Type} [DecidableEq S] [Finite S] (a b : S)

/-- Each nonempty register marks one state. The empty register marks none. -/
def probe : ClosedSystem (Option S) S where
  step z := (none, if z.1 = some z.2 then a else b)

theorem cell_iff (diff : a ≠ b) (D : Set S) : (probe a b).Cell S D ↔ D ≠ Set.univ := by
  constructor
  · rintro h rfl
    apply h.2.collision id
    intro i j eq
    have same (s : S) : (if i = some s then a else b) = (if j = some s then a else b) :=
      congrFun eq ⟨s, trivial⟩
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some t => exact (diff (by simpa using (same t).symm)).elim
    | some s =>
      by_contra ne
      exact diff (by simpa [Ne.symm ne] using same s)
  · intro proper
    obtain ⟨s, out⟩ := (Set.ne_univ_iff_exists_notMem _).mp proper
    refine ⟨fun _ _ _ _ => rfl, Width.of_cover (fun t => (probe a b).response D (some t)) ?_⟩
    rintro (_ | t)
    · refine ⟨s, funext fun x => ?_⟩
      have ne : s ≠ x.val := fun eq => out (eq.symm ▸ x.property)
      simp [response, act, probe, ne]
    · exact ⟨t, rfl⟩

/-- All proper subsets fit. No smaller witness than the number of
commands can refute the uniform reading on the whole plant. -/
theorem admits_iff_nonconstant {O : Type} (diff : a ≠ b) (r : S → O) :
    (probe a b).Admits S r ↔ ∃ x y, r x ≠ r y := by
  let _ : Nonempty S := ⟨a⟩
  rw [admits_iff]
  simp only [cell_iff a b diff, Set.ne_univ_iff_exists_notMem, Set.mem_ofPred_eq]
  constructor
  · intro all
    obtain ⟨y, hy⟩ := all (r a)
    exact ⟨y, a, hy⟩
  · rintro ⟨x, y, ne⟩ o
    by_contra! all
    exact ne ((all x).trans (all y).symm)

/-- Every pair may share a reading, but no sensor is coarsest. -/
theorem no_coarsest :
    ¬ ∃ (O : Type) (r : Fin 3 → O), (probe (0 : Fin 3) 1).Coarsest (Fin 3) r := by
  rw [coarsest_iff]
  intro ok
  have all : (probe (0 : Fin 3) 1).neighbors (Fin 3) 0 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro i
    apply (cell_iff (0 : Fin 3) 1 (by decide) {0, i}).mpr
    obtain ⟨j, h, g⟩ := (by decide : ∀ i : Fin 3, ∃ j, j ≠ 0 ∧ j ≠ i) i
    exact (Set.ne_univ_iff_exists_notMem _).mpr ⟨j, by simp [h, g]⟩
  apply (cell_iff (0 : Fin 3) 1 (by decide) _).mp (ok 0)
  rw [all, Set.insert_eq_of_mem (Set.mem_univ _)]

end Probes

section Registers

/-- The first bit is retained and the second is erased. -/
def latch (read : Bool × Bool → Bool) : ClosedSystem (Bool × Bool) Bool where
  step z := ((z.1.1, false), read z.1)

def steady := latch Prod.fst
def pulse := latch Prod.snd

theorem same_signal : steady.signal = pulse.signal := rfl

theorem same_interface : steady.induced.Equivalent pulse.induced (Equiv.refl _) := by
  apply Plant.Equivalent.of_simulates
  · apply (steady.induced.simulates_iff pulse.induced id id (fun _ => rfl)).mpr
    exact fun m => ⟨_, ⟨.step (fun _ => m.swap) (fun _ => .done), rfl⟩, fun _ => rfl⟩
  · apply (pulse.induced.simulates_iff steady.induced id id (fun _ => rfl)).mpr
    exact fun m => ⟨_, ⟨.step (fun _ => m.swap) (fun _ => .done), rfl⟩, fun _ => rfl⟩

theorem same_first : steady.available Set.univ 1 = pulse.available Set.univ 1 := by
  ext f
  constructor <;> rintro ⟨m, _, rfl⟩ <;> exact ⟨m.swap, trivial, rfl⟩

private theorem held (m : Bool × Bool) (s : Bool) (n : ℕ) :
    steady.run (n + 1) m s = m.1 := by
  have mem (k : ℕ) : (history steady.step (m, s) k).1.1 = m.1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [history_succ]; exact ih
  rw [run, history_succ]
  exact mem n

theorem steady_complete : steady.Complete Set.univ := by
  rw [complete_iff]
  refine ⟨Set.univ_nonempty, fun n cmd next _ => ?_⟩
  let o := steady.signal false
  cases n with
  | zero => exact ⟨cmd o, trivial, rfl⟩
  | succ n =>
    refine ⟨next o, trivial, funext fun s => ?_⟩
    rw [held, held]
    rfl

theorem pulse_incomplete : ¬ pulse.Complete Set.univ := by
  intro ok
  have possible := same_interface.forward (steady.implements 2 (true, true))
  obtain ⟨m, _, eq⟩ := ok 2 _ possible
  exact Bool.false_ne_true (congrFun eq false)

end Registers
end Rati.Physics.Embedded.InterfaceExamples
