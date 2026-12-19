/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlExtraSensor

/-!
# A maximal representative of an exact timed intervention menu

The coarsening forced by all timed conflict blocks is the finest
observable signal that can be added without gaining an intervention.
It can be added together with every one-tick command, simultaneously.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {S O A V T U B : Type} (P : Plant S O A)

/-- Two inputs lie in one response block at some common deadline. -/
def timedLink (x y : S) : Prop := ∃ n, y ∈ block (P.layer n) x

abbrev Signal := Quot P.timedLink

def timedSignal : S → P.Signal := Quot.mk P.timedLink

/-- Use the finest signal preserving the timed menus and offer every
one-tick response as a command in its own right. -/
def maximal : Plant S P.Signal (P.layer 1) :=
  ⟨P.timedSignal, fun x f => f.val x⟩

theorem timedSignal_iff (read : S → V) :
    Function.FactorsThrough read P.timedSignal ↔
      ∀ k, ∀ i j, j ∈ block (P.layer k) i → read i = read j := by
  constructor
  · exact fun h k i j link => h (Quot.sound (r := P.timedLink) ⟨k, link⟩)
  · intro all i j eq
    change Quot.mk P.timedLink i = Quot.mk P.timedLink j at eq
    have path := Quot.eqvGen_exact eq
    clear eq
    induction path with
    | rel x y edge =>
      obtain ⟨k, link⟩ := edge
      exact all _ _ _ link
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r

theorem sense_factors : Function.FactorsThrough P.sense P.timedSignal :=
  (P.timedSignal_iff _).mpr fun _ _ _ link => P.block_reading _ id (fun _ => id) link

variable [Nonempty A] (fin : P.FiniteLayers)
include fin

theorem timedSignal_universal (read : S → V) :
    (∃! g, g ∘ P.timedSignal = read) ↔ ∀ n, P.UnchangedThrough read n := by
  have eq : (∀ n, P.UnchangedThrough read n) ↔ Function.FactorsThrough read P.timedSignal := by
    simp only [P.timedSignal_iff, P.unchangedThrough_iff_blocks _ fin]
    exact ⟨fun h n => h n n le_rfl, fun h _ k _ => h k⟩
  rw [eq, P.timedSignal_iff]
  constructor
  · rintro ⟨g, rfl, _⟩ k i j edge
    exact congrArg g (show P.timedSignal i = P.timedSignal j from
      Quot.sound (r := P.timedLink) ⟨k, edge⟩)
  · intro h
    refine ⟨Quot.lift read (fun i j e => ?_), rfl, fun g eq => funext fun c => ?_⟩
    · obtain ⟨k, link⟩ := e
      exact h k i j link
    · exact Quot.inductionOn c (fun x => congrFun eq x)

theorem factors_iff_selects (read : S → V) :
    Function.FactorsThrough read P.timedSignal ↔ ∀ n, Selects (P.layer n) read := by
  simp only [P.timedSignal_iff, selects_iff (fin _) (P.layer_nonempty _)]

/-- Test a proposed enlargement. When Q already simulates P, changes
of both sensor and commands are harmless exactly under these two tests. -/
theorem equivalent_of_extension_iff (Q : Plant T U B) (e : S ≃ T)
    (old : Q.Simulates P e.symm) :
    P.Equivalent Q e ↔ P.HasCommands Q e ∧ Function.FactorsThrough (Q.sense ∘ e) P.timedSignal := by
  rw [P.factors_iff_selects fin]
  exact ⟨fun eq => ⟨eq.hasCommands, eq.selects⟩, fun h =>
    Equivalent.of_simulates (P.simulates_of_selects Q e h.1 h.2) old⟩

theorem maximal_equivalent : P.Equivalent P.maximal (Equiv.refl S) := by
  have back : P.maximal.Simulates P id := by
    have lift (k) : Selects (P.maximal.layer k) (P.sense ∘ id) := by
      intro f ok
      let decode : P.Signal → O :=
        Quot.lift P.sense fun i j edge => P.sense_factors (Quot.sound edge)
      exact P.maximal.layer_selects k (fun o => f (decode o)) (fun _ => ok _)
    apply P.maximal.simulates_of_selects P id _ lift
    exact fun a => ⟨_, P.maximal.fixed_command ⟨_, P.fixed_command a⟩, fun _ => rfl⟩
  apply (P.equivalent_of_extension_iff fin _ _ back).mpr
  exact ⟨fun a => ⟨_, a.property, fun _ => rfl⟩, fun _ _ eq => eq⟩

end Rati.Physics.Embedded.Plant
