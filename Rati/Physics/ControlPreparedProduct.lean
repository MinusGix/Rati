/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPreparation

/-!
# Intrinsic intervention menus from edits and a clock

A word of edits is issued uniformly from an unknown whole state. Then
the actual dynamics runs without additional inputs. The observable
history of the invariant context must be a function of that context alone.
This menu does not depend on first finding a register layout.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A M : Type} (E : EditAction X A) (step : X → X)

/-- The future of the invariant environment following an edit. Time
zero is the end of preparation. The word and the drift have separate clocks. -/
def observe (x : X) (n : ℕ) := E.env (history step x n)

/-- One edit word realizes a transformation at every time. The unknown
part of the start must not affect the resulting external history. -/
def interventions : Set (ℕ → E.Context → E.Context) :=
  {f | ∃ w, ∀ x n, E.observe step (E.execute w x) n = f n (E.env x)}

def controls : ControlFamily E.Context (E.interventions step) ℕ := ⟨Subtype.val⟩

/-- The choice of a word is represented by the entire prepared section,
without remembering any implementation details of the word. -/
def prepared : ControlFamily E.Context E.Setting ℕ :=
  ⟨fun r n s => E.observe step (r.state s) n⟩

theorem mem_interventions (f : ℕ → E.Context → E.Context) :
    f ∈ E.interventions step ↔ E.Can {x | ∀ n, E.observe step x n = f n (E.env x)} := by
  simp only [interventions, Can, Set.mem_ofPred_eq, env_execute]

theorem prepared_iff [Nonempty E.Setting] :
    E.interventions step = Set.range (E.prepared step).run := by
  ext f
  rw [mem_interventions, E.can_iff_setting]
  constructor
  · rintro ⟨r, h⟩
    refine ⟨r, funext fun n => funext fun s => ?_⟩
    simpa only [Setting.context, prepared] using h s n
  · rintro ⟨r, rfl⟩
    exact ⟨r, fun s n => by rw [Setting.context]; rfl⟩

theorem controls_iff [Nonempty E.Setting] (d : E.Context → E.Context → E.Context) :
    (E.controls step).Split d ↔ (E.prepared step).Split d := by
  let q (r : E.Setting) : E.interventions step :=
    ⟨(E.prepared step).run r, by rw [prepared_iff]; exact ⟨r, rfl⟩⟩
  have onto : Function.Surjective q := by
    rintro ⟨f, hf⟩
    rw [prepared_iff] at hf
    obtain ⟨r, rfl⟩ := hf
    exact ⟨r, rfl⟩
  exact (ControlFamily.split_iff_of_surjective q onto (fun _ => rfl) d).symm

/-- No observed coordinates, register labels, synchronization or exact
knowledge of the initial state are required for this product test. -/
theorem controls_product_iff [Nonempty X] [Finite X] (ok : (E.interventions step).Nonempty) :
    (E.controls step).HasProduct ↔ (E.controls step).Compatible := by
  let _ : Finite E.Context := Finite.of_surjective E.env E.covers
  let _ : Nonempty E.Context := ⟨E.env (Classical.arbitrary X)⟩
  let _ : Nonempty (E.interventions step) := ok.to_subtype
  exact (E.controls step).finite_product_iff

namespace Register

variable {E} (c : E.Register M)

/-- Running the reexpressed step commutes with projecting an actual history. -/
theorem observe_eq (x : X) (n : ℕ) :
    E.observe step x n = (c.close step).run n (c.read x) (E.env x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change E.observe step (step x) n =
      (history (c.close step).step ((c.close step).step (c.read x, E.env x)) n).2
    rw [c.close_step]
    exact ih _

variable [Nonempty X]

/-- A physical section has a unique register value, uniform across
contexts, and every writable value arises this way. -/
theorem settings :
    ∃ e : E.Setting ≃ c.writable, ∀ r s, (e r).val = c.read (r.state s) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let f (r : E.Setting) : c.writable :=
    ⟨c.read (r.state (E.env x)), (c.ready_iff _).mp ⟨r, by rw [r.context]⟩⟩
  have inj : Function.Injective f := by
    intro r t same
    exact c.faithful (E.env x) (c.product.1 (Prod.ext (congrArg Subtype.val same)
      ((r.context _).trans (t.context _).symm)))
  have onto : Function.Surjective f := by
    intro m
    obtain ⟨z, pair⟩ := c.product.2 (m.val, E.env x)
    have read : c.read z = m.val := congrArg Prod.fst pair
    obtain ⟨r, eq⟩ := (c.ready_iff z).mpr (read.symm ▸ m.property)
    exact ⟨r, Subtype.ext ((c.independent r _ (E.env z)).trans
      ((congrArg c.read eq).trans read))⟩
  exact ⟨Equiv.ofBijective f ⟨inj, onto⟩, fun r s => c.independent r _ s⟩

theorem prepared_eq :
    ∃ e : E.Setting ≃ c.writable, ∀ r, (E.prepared step).run r =
      ((c.close step).trajectories c.writable).run (e r) := by
  obtain ⟨e, eq⟩ := c.settings
  refine ⟨e, fun r => funext fun n => funext fun s => ?_⟩
  change E.observe step (r.state s) n = (c.close step).run n (e r).val s
  rw [c.observe_eq, eq r s, r.context]

/-- With a reset available, a proposed intervention is physically
implementable exactly when a writable register value realizes it. -/
theorem implements_iff [Nonempty E.Setting] (f : ℕ → E.Context → E.Context) :
    f ∈ E.interventions step ↔
      ∃ m ∈ c.writable, ∀ n, (c.close step).run n m = f n := by
  obtain ⟨e, eq⟩ := c.prepared_eq step
  rw [E.prepared_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨_, (e r).property, fun n => congrFun (eq r).symm n⟩
  · rintro ⟨m, hm, out⟩
    obtain ⟨r, hit⟩ := e.surjective ⟨m, hm⟩
    refine ⟨r, ?_⟩
    rw [eq, hit]
    exact funext out

/-- Any layout yields exactly the same physical splits, even if the
layout itself is noncanonical. -/
theorem controls_split [Nonempty E.Setting] (d : E.Context → E.Context → E.Context) :
    (E.controls step).Split d ↔ ((c.close step).trajectories c.writable).Split d := by
  obtain ⟨e, eq⟩ := c.prepared_eq step
  exact (E.controls_iff step d).trans (ControlFamily.split_iff_of_surjective e e.surjective eq d)

end Register
end Rati.Physics.EditAction
