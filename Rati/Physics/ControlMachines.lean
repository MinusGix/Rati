/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlJoint

/-!
# Reconstructing the independent machines

When probe responses form a full product, the reduced closed system
itself is conjugate to a product of closed systems. Both the environmental
and memory coordinates are determined up to relabeling. The same theorem
applies to an original implementation with no redundant memory states.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

open ControlFactors

variable {S M I : Type} {V U : I → Type} (F : ClosedSystem M S)
  (view : (i : I) → S → V i) (mem : (i : I) → M → U i)

/-- A coordinate records the whole response of its part to each input test. -/
def record (i : I) (m : M) (t : List S × List S) (x : S) :=
  view i (F.probes.run m t x)

/-- States and registers can be assembled independently. Each pair of
local coordinates determines its own next pair. There is no condition
that every memory coordinate varies. A passive component can have none. -/
structure MachineProduct : Prop where
  state_inj : Function.Injective (fun s i => view i s)
  memory_inj : Function.Injective (fun m i => mem i m)
  states : Combines view
  memories : Combines mem
  step : ∀ i m n x y, mem i m = mem i n → view i x = view i y →
    mem i (F.update m x) = mem i (F.update n y) ∧ view i (F.act x m) = view i (F.act y n)

variable {F view mem}

/-- One state and one memory per site, assembled simultaneously. -/
theorem product_of_observable (obs : F.Observable) (v : F.probes.ProductView view) :
    F.MachineProduct view (F.record view) := by
  refine ⟨v.faithful, ?_, v.combine, v.controls, ?_⟩
  · intro m n eq
    exact obs (funext fun t => funext fun x =>
      v.faithful (funext fun i => congrFun (congrFun (congrFun eq i) t) x))
  · intro i m n x y memory state
    have same (t) : view i (F.probes.run m t x) = view i (F.probes.run n t y) :=
      (v.localAt i m t x y state).trans (congrFun (congrFun memory t) y)
    refine ⟨funext fun t => funext fun s => ?_, same ([], [])⟩
    unfold record
    rw [F.shift, F.shift, same]

/-- Reduction preserves full product presentations on the same external
coordinates. Each reduced choice has a representative. -/
theorem Reduction.product {K : Type} {G : ClosedSystem K S} {q : M → K}
    (h : F.Reduction G q) (v : F.probes.ProductView view) : G.probes.ProductView view := by
  refine ⟨v.faithful, v.varies, ?_, v.combine, ?_, fun d hd =>
    v.covers d ((h.probe_split d).mpr hd)⟩
  · intro i k
    obtain ⟨m, rfl⟩ := h.onto k
    rw [← h.probes]
    exact v.localAt i m
  · intro g
    choose f hit using fun i => h.onto (g i)
    obtain ⟨m, eq⟩ := v.controls f
    refine ⟨q m, fun i => funext fun t => funext fun x => ?_⟩
    simp only [← hit, ← h.probes]
    exact congrFun (congrFun (eq i) t) x

theorem reduced_product (v : F.probes.ProductView view) :
    F.reduced.MachineProduct view (F.reduced.record view) :=
  product_of_observable F.reduced_observable (F.reduces.product v)

namespace MachineProduct

variable (h : F.MachineProduct view mem)

include h in
private theorem local_response (i : I) (m n : M) (t : List S × List S) (x y : S)
    (eq : mem i m = mem i n) (same : view i x = view i y) :
    view i (F.probes.run m t x) = view i (F.probes.run n t y) := by
  have before (p : List S) (m n : M) (ok : mem i m = mem i n) :
      mem i (F.after m p) = mem i (F.after n p) := by
    induction p generalizing m n with
    | nil => exact ok
    | cons s p ih => exact ih _ _ (h.step i m n s s ok rfl).1
  have tail (w : List S) (m n : M) (x y : S)
      (ok : mem i m = mem i n) (e : view i x = view i y) :
      view i (F.last m x w) = view i (F.last n y w) := by
    induction w generalizing m n x y with
    | nil => exact (h.step i m n x y ok e).2
    | cons s w ih => exact ih _ _ s s (h.step i m n x y ok e).1 rfl
  exact tail t.2 _ _ _ _ (before t.1 m n eq) same

include h in
/-- Any physical product covering every externally valid split supplies
a full product of the probe responses. -/
theorem productView (varies : ∀ i, ∃ s t, view i s ≠ view i t)
    (covers : F.probes.Covers view) : F.probes.ProductView view := by
  refine ⟨h.state_inj, varies, fun i m t x y => h.local_response i m m t x y rfl,
    h.states, fun f => ?_, covers⟩
  obtain ⟨m, ok⟩ := h.memories f
  exact ⟨m, fun i => funext fun t => funext fun x => h.local_response i _ _ t x x (ok i) rfl⟩

include h in
/-- Memory at each site is forced as well. Compare two registers which
look the same there, replacing only that site in the second register. -/
theorem memory_iff (obs : F.Observable) (i : I) (m n : M) :
    mem i m = mem i n ↔ F.record view i m = F.record view i n := by
  classical
  refine ⟨fun eq => funext fun t => funext fun x => h.local_response i m n t x x eq rfl,
    fun same => ?_⟩
  obtain ⟨k, eq⟩ := h.memories (fun j => if j = i then m else n)
  have at_i : mem i k = mem i m := by simpa using eq i
  have keq : k = n := by
    refine obs (funext fun t => funext fun s => h.state_inj (funext fun j => ?_))
    by_cases ji : j = i
    · subst j
      exact (h.local_response i k m t s s at_i rfl).trans (congrFun (congrFun same t) s)
    · exact h.local_response j k n t s s (by simpa [ji] using eq j) rfl
  exact at_i.symm.trans (congrArg (mem i) keq)

variable (view mem)

/-- The actual values attained by the projections are the local states. -/
def project (z : M × S) (i : I) : Set.range (mem i) × Set.range (view i) :=
  (Set.rangeFactorization _ z.1, Set.rangeFactorization _ z.2)

include h in
theorem bijective : Function.Bijective (project view mem) := by
  constructor
  · intro x y eq
    exact Prod.ext (h.memory_inj (funext fun i => congrArg (fun z => z.1.val) (congrFun eq i)))
      (h.state_inj (funext fun i => congrArg (fun z => z.2.val) (congrFun eq i)))
  · intro f
    choose m ma using fun i => (f i).1.property
    choose s sa using fun i => (f i).2.property
    obtain ⟨a, ma'⟩ := h.memories m
    obtain ⟨b, sa'⟩ := h.states s
    exact ⟨(a, b), funext fun i => Prod.ext (Subtype.ext ((ma' i).trans (ma i)))
      (Subtype.ext ((sa' i).trans (sa i)))⟩

variable (F)

/-- Choose representatives only to define the local step. Its result
is independent of the choice by the next theorem. -/
noncomputable def component (i : I) : ClosedSystem (Set.range (mem i)) (Set.range (view i)) :=
  ⟨fun z => project view mem (F.step (z.1.property.choose, z.2.property.choose)) i⟩

include h in
theorem conjugate (z : M × S) :
    project view mem (F.step z) =
      fun i => (component F view mem i).step (project view mem z i) := by
  funext i
  let q := project view mem z i
  obtain ⟨a, b⟩ := h.step i z.1 q.1.property.choose z.2 q.2.property.choose
    q.1.property.choose_spec.symm q.2.property.choose_spec.symm
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)

end MachineProduct

/-- The reduced computation is a product of independent machines that
exhibits every valid probe split. Each machine has a nonconstant external
coordinate. Internal memory with no external effect has already been removed. -/
def HasMachines (F : ClosedSystem M S) : Prop :=
  ∃ (I : Type) (V U : I → Type) (view : (i : I) → S → V i)
    (mem : (i : I) → F.Memory → U i),
    F.reduced.MachineProduct view mem ∧ (∀ i, ∃ s t, view i s ≠ view i t) ∧
    F.probes.Covers view

theorem machines_iff (F : ClosedSystem M S) : F.HasMachines ↔ F.probes.HasProduct := by
  constructor
  · rintro ⟨I, V, _, view, _, h, varies, covers⟩
    have v := h.productView varies fun d hd =>
      covers d ((F.reduces.probe_split d).mpr hd)
    refine ⟨I, V, view, h.state_inj, varies, ?_, h.states, ?_, covers⟩
    · intro i m
      rw [F.reduces.probes]
      exact v.localAt i _
    · intro f
      obtain ⟨k, ok⟩ := v.controls (F.remember ∘ f)
      obtain ⟨m, rfl⟩ := F.remember_surjective k
      refine ⟨m, fun i => funext fun t => funext fun x => ?_⟩
      simp only [F.reduces.probes]
      exact congrFun (congrFun (ok i) t) x
  · rintro ⟨I, V, view, v⟩
    exact ⟨I, V, _, view, F.reduced.record view, reduced_product v, v.varies, v.covers⟩

/-- A finite external state space suffices. There is no bound on memory. -/
theorem finite_machines_iff (F : ClosedSystem M S) [Nonempty M] [Nonempty S] [Finite S] :
    F.HasMachines ↔ F.probes.Compatible :=
  F.machines_iff.trans F.probes.finite_product_iff

end Rati.Physics.Embedded.ClosedSystem
