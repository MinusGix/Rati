/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSimulation
public import Rati.Physics.ControlMenu

/-!
# Operational information for simulating another interface

A state distinction is usable in a response table if one can choose a
different feasible response for each value of that distinction. This
gives a test for simulation even without a map decoding one sensor from
the other. In both directions it characterizes timed equivalence.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {S O A T U B V : Type} (P : Plant S O A) (Q : Plant T U B)

/-- Exact transformations indexed by the possible starts. -/
def layer (n : ℕ) : Set (S → S) := {f | P.Implements n f}

theorem layer_eq (n : ℕ) :
    P.layer n = P.menu n id (fun _ => id) := rfl

theorem layer_selects (n : ℕ) : Selects (P.layer n) P.sense := by
  intro f works
  change ∀ o, ∃ p : Plan O A n, p.run P = f o at works
  choose p eq using works
  exact ⟨Plan.select p, funext fun s => (Plan.run_select P p s).trans (congrFun (eq _) _)⟩

theorem fixed_command (a : A) : P.Implements 1 (fun x => P.advance x a) :=
  ⟨.step (fun _ => a) (fun _ => .done), rfl⟩

/-- Raw commands of Q can be enacted in one tick through the state map. -/
def HasCommands (π : S → T) : Prop :=
  ∀ b, ∃ f, P.Implements 1 f ∧ ∀ s, π (f s) = Q.advance (π s) b

/-- Up to the specified deadline it suffices for the abstract reading
to be operationally observable in each concrete table. It need not be
decodable from the concrete sensor. -/
theorem simulate_until (π : S → T) (n : ℕ) (commands : P.HasCommands Q π)
    (info : ∀ k ≤ n, Selects (P.layer k) (Q.sense ∘ π)) (g) (ok : Q.Implements n g) :
    ∃ f, P.Implements n f ∧ ∀ s, π (f s) = g (π s) := by
  obtain ⟨p, rfl⟩ := ok
  induction p with
  | done => exact ⟨id, ⟨.done, rfl⟩, fun _ => rfl⟩
  | @step k send next ih =>
    choose head one first using commands
    choose tail later rest using fun o => ih o (fun t le => info t (by omega))
    let branch (o : U) := tail o ∘ head (send o)
    have live (o) : branch o ∈ P.layer (k + 1) := by
      rw [Nat.add_comm]
      exact (one (send o)).seq (later o)
    refine ⟨_, info _ le_rfl branch live, fun s => ?_⟩
    simp only [branch, Function.comp_apply, rest, first, Plan.run]

theorem simulates_of_selects (π : S → T) (commands : P.HasCommands Q π)
    (info : ∀ k, Selects (P.layer k) (Q.sense ∘ π)) : P.Simulates Q π :=
  fun n => P.simulate_until Q π n commands (fun k _ => info k)

variable {P Q} {e : S ≃ T}

theorem Equivalent.hasCommands (eq : P.Equivalent Q e) : P.HasCommands Q e :=
  fun b => eq.simulates 1 _ (Q.fixed_command b)

theorem Equivalent.transfer (eq : P.Equivalent Q e) {n : ℕ} {read : T → V}
    (can : Selects (Q.layer n) read) : Selects (P.layer n) (read ∘ e) := by
  intro f live
  let g (o : V) := fun t => e (f o (e.symm t))
  have good (o) : g o ∈ Q.layer n := eq.forward (live o)
  have mix := can g good
  exact (eq n _ _ (fun s => by simp only [g, Function.comp_apply]; rw [e.symm_apply_apply])).mpr mix

theorem Equivalent.selects (eq : P.Equivalent Q e) (n : ℕ) :
    Selects (P.layer n) (Q.sense ∘ e) := eq.transfer (Q.layer_selects n)

/-- Equality of all timed transformation menus via two comparisons of
primitive commands and of the observability of the two sensors. -/
theorem equivalent_iff_selects :
    P.Equivalent Q e ↔
      (P.HasCommands Q e ∧ ∀ n, Selects (P.layer n) (Q.sense ∘ e)) ∧
      (Q.HasCommands P e.symm ∧ ∀ n, Selects (Q.layer n) (P.sense ∘ e.symm)) :=
  ⟨fun eq => ⟨⟨eq.hasCommands, eq.selects⟩, eq.symm.hasCommands, eq.symm.selects⟩,
    fun h => Equivalent.of_simulates (P.simulates_of_selects Q e h.1.1 h.1.2)
      (Q.simulates_of_selects P e.symm h.2.1 h.2.2)⟩

end Rati.Physics.Embedded.Plant
