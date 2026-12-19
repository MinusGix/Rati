/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlAnchors
public import Rati.Physics.ControlMachines

/-!
# Control menus after inferring a register

Express any autonomous law in the recovered coordinates. If the register
is canonical, different presentations preserve unforced trajectories,
probe products and timed replacement menus. A noninjective reduction
always preserves probe splits but can lose a sensor distinction.
-/

@[expose] public section

namespace Rati.Physics

open Embedded

namespace Embedded.ClosedSystem.Reduction

variable {M N S : Type} {F : ClosedSystem M S} {G : ClosedSystem N S}
  {q : M → N} (h : F.Reduction G q)
include h

theorem available (B : Set M) (n : ℕ) : F.available B n = G.available (q '' B) n := by
  ext f
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨_, ⟨m, hm, rfl⟩, (h.run m n).symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m, hm, h.run m n⟩

/-- Quotienting the memory can discard information from the inferred
signal. It cannot increase the inferred control menu. -/
theorem simulates : F.induced.Simulates G.induced id := by
  choose rep hit using fun i => h.onto i
  let decode (u : M → M) (i : N) := q (u (rep i))
  have reads (s : S) : decode (F.induced.sense s) = G.induced.sense (id s) := by
    funext i
    exact (h.update (rep i) s).trans (congrArg (fun v => G.update v s) (hit i))
  apply (F.induced.simulates_iff _ id decode reads).mpr
  intro i
  exact ⟨_, ⟨Plan.finish (rep i) [], rfl⟩, fun s =>
    (h.act (rep i) s).trans (congrArg (G.act s) (hit i))⟩

theorem inverse {e : M ≃ N} (eq : q = e) : G.Reduction F e.symm := by
  subst q
  refine ⟨e.symm.surjective, fun m s => ?_, fun m s => ?_⟩
  · apply e.injective
    rw [Equiv.apply_symm_apply, h.update, Equiv.apply_symm_apply]
  · rw [h.act, Equiv.apply_symm_apply]

theorem equivalent {e : M ≃ N} (eq : q = e) :
    F.induced.Equivalent G.induced (Equiv.refl _) :=
  Plant.Equivalent.of_simulates h.simulates (h.inverse eq).simulates

end Embedded.ClosedSystem.Reduction

namespace EditAction

variable {X A M N Y : Type} (E : EditAction X A)

/-- Verify a proposed register using any concrete representation of
the invariant environment. -/
def registerOf (read : X → M) (outside : X → Y)
    (prod : Function.Bijective (fun x => (read x, outside x)))
    (env : ∀ x y, E.env x = E.env y ↔ outside x = outside y)
    (locality : ∀ x y, read x = read y → ∀ a, read (E.move x a) = read (E.move y a)) :
    E.Register M where
  read := read
  stable := locality
  bijective s := by
    constructor
    · intro x y same
      exact Subtype.ext (prod.1 (Prod.ext same
        ((env ..).mp (x.property.trans y.property.symm))))
    · intro m
      obtain ⟨z, rfl⟩ := E.covers s
      obtain ⟨x, eq⟩ := prod.2 (m, outside z)
      exact ⟨⟨x, (env ..).mpr (congrArg Prod.snd eq)⟩, congrArg Prod.fst eq⟩

namespace Register

variable {E} (c : E.Register M) (d : E.Register N)

/-- Express an actual whole-state update in register and environment
coordinates. The update need not itself be among the designated edits. -/
noncomputable def close (step : X → X) : ClosedSystem M E.Context :=
  ⟨c.chart ∘ step ∘ c.chart.symm⟩

theorem close_step (step : X → X) (x : X) :
    (c.close step).step (c.read x, E.env x) = (c.read (step x), E.env (step x)) := by
  change c.chart (step (c.chart.symm (c.chart x))) = c.chart (step x)
  rw [Equiv.symm_apply_apply]

/-- Every primitive edit acts on the register alone and by the same
rule in every context. -/
theorem local_edits [Nonempty X] (a : A) :
    ∃! f : M → M, ∀ m s, (c.close (fun x => E.move x a)).step (m, s) = (f m, s) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  let ref := E.env x
  let f (m) := c.read (E.move (c.chart.symm (m, ref)) a)
  have read (m s) : c.read (c.chart.symm (m, s)) = m :=
    congrArg Prod.fst (c.chart.apply_symm_apply (m, s))
  have ok (m s) : (c.close (fun y => E.move y a)).step (m, s) = (f m, s) := by
    refine Prod.ext (c.stable _ _ ((read m s).trans (read m ref).symm) a) ?_
    exact (E.fixed _ a).trans (congrArg Prod.snd (c.chart.apply_symm_apply (m, s)))
  refine ⟨f, ok, fun g good => funext fun m => ?_⟩
  exact congrArg Prod.fst ((good m ref).symm.trans (ok m ref))

theorem reduction (e : M ≃ N) (same : ∀ x, e (c.read x) = d.read x) (step : X → X) :
    (c.close step).Reduction (d.close step) e := by
  have eq (m s) : (e ((c.close step).step (m, s)).1, ((c.close step).step (m, s)).2) =
      (d.close step).step (e m, s) := by
    obtain ⟨x, hx⟩ := c.product.2 (m, s)
    have hm : c.read x = m := congrArg Prod.fst hx
    have hs : E.env x = s := congrArg Prod.snd hx
    rw [← hm, ← hs, same, c.close_step, d.close_step, same]
  exact ⟨e.surjective, fun m s => congrArg Prod.fst (eq m s),
    fun m s => congrArg Prod.snd (eq m s)⟩

end Register

/-- The same register translation works for every possible base law. -/
theorem Canonical.transport {E : EditAction X A} (h : E.Canonical)
    (c : E.Register M) (d : E.Register N) :
    ∃! e : M ≃ N, (∀ x, e (c.read x) = d.read x) ∧
      ∀ step, (c.close step).Reduction (d.close step) e := by
  obtain ⟨e, same, unique⟩ := h.2 M N c d
  exact ⟨e, ⟨same, c.reduction d e same⟩, fun f hf => unique f hf.1⟩

theorem Canonical.timed {E : EditAction X A} (h : E.Canonical)
    (c : E.Register M) (d : E.Register N) (step : X → X) :
    (c.close step).induced.Equivalent (d.close step).induced (Equiv.refl _) := by
  obtain ⟨e, _, all⟩ := (h.transport c d).exists
  exact (all step).equivalent (e := e) rfl

theorem Canonical.machines {E : EditAction X A} (h : E.Canonical)
    (c : E.Register M) (d : E.Register N) (step : X → X) :
    (c.close step).HasMachines ↔ (d.close step).HasMachines := by
  obtain ⟨e, _, all⟩ := (h.transport c d).exists
  have r := all step
  rw [ClosedSystem.machines_iff, ClosedSystem.machines_iff]
  exact ⟨fun ⟨I, V, v, p⟩ => ⟨I, V, v, r.product p⟩,
    fun ⟨I, V, v, p⟩ => ⟨I, V, v, (r.inverse (e := e) rfl).product p⟩⟩

end EditAction
end Rati.Physics
