/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.EditDynamics
public import Mathlib.Logic.Equiv.Basic

/-!
# Inferring a register boundary from a family of edits

Given named edits on whole states, the finest unchanged description is
the weak component of the action. A uniform register exists exactly when
the components are mutually isomorphic as labeled action systems. The
register is unique up to a single relabeling exactly when the alignments
between distinct components are unique.
-/

@[expose] public section

namespace Rati.Physics

/-- Candidate local operations on the entire system, with no initial
factorization of its states. The label of an operation is fixed globally. -/
structure EditAction (X A : Type) where
  move : X → A → X

namespace EditAction

variable {X A M N : Type} (E : EditAction X A)

/-- A one-way edit still preserves anything declared external to it.
Ignore direction only for this equivalence relation. -/
def connected : Setoid X :=
  let edge (x y : X) := ∃ a, E.move x a = y
  ⟨Relation.EqvGen edge, Relation.EqvGen.is_equivalence _⟩

/-- The finest invariant environment. -/
def Context := Quotient E.connected

def env (x : X) : E.Context := Quotient.mk _ x

theorem covers : Function.Surjective E.env := Quotient.mk_surjective

@[simp] theorem fixed (x : X) (a : A) : E.env (E.move x a) = E.env x :=
  Eq.symm (Quotient.sound (Relation.EqvGen.rel _ _ ⟨a, rfl⟩))

theorem invariant_iff {Y : Type} (read : X → Y) :
    (∀ x a, read (E.move x a) = read x) ↔ ∃! f : E.Context → Y, f ∘ E.env = read := by
  constructor
  · intro ok
    have well : ∀ x y, E.connected x y → read x = read y := by
      intro x y h
      change Relation.EqvGen (fun u v => ∃ a, E.move u a = v) x y at h
      induction h with
      | rel x _ edge =>
        obtain ⟨a, rfl⟩ := edge
        exact (ok x a).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ l r => exact l.trans r
    refine ⟨Quotient.lift read well, rfl, fun g hg => funext fun s => ?_⟩
    obtain ⟨x, rfl⟩ := E.covers s
    exact congrFun hg x
  · rintro ⟨f, rfl, _⟩ x a
    simp

def Fiber (s : E.Context) := {x // E.env x = s}

def localMove {s : E.Context} (x : E.Fiber s) (a : A) : E.Fiber s :=
  ⟨E.move x.val a, (E.fixed x.val a).trans x.property⟩

/-- Two contexts can use the same register labels if the whole
labeled action tables can be matched. -/
structure Alignment (s t : E.Context) where
  map : E.Fiber s ≃ E.Fiber t
  commutes : ∀ x a, map (E.localMove x a) = E.localMove (map x) a

def Uniform : Prop := ∀ s t, Nonempty (E.Alignment s t)

/-- Every register value occurs exactly once in every context. Edits
can update the register without reading the context. -/
structure Register (M : Type) where
  read : X → M
  bijective : ∀ s : E.Context, Function.Bijective (fun x : E.Fiber s => read x.val)
  stable : ∀ x y, read x = read y → ∀ a, read (E.move x a) = read (E.move y a)

def Canonical : Prop :=
  (∃ M : Type, Nonempty (E.Register M)) ∧
    ∀ (M N : Type) (c : E.Register M) (d : E.Register N),
      ∃! f : M ≃ N, ∀ x, f (c.read x) = d.read x

variable {E} {s t u : E.Context}

namespace Alignment

@[ext] theorem ext {f g : E.Alignment s t} (h : ∀ x, f.map x = g.map x) : f = g := by
  cases f
  cases g
  cases Equiv.ext h
  rfl

def refl (s : E.Context) : E.Alignment s s := ⟨Equiv.refl _, fun _ _ => rfl⟩

def symm (f : E.Alignment s t) : E.Alignment t s where
  map := f.map.symm
  commutes x a := f.map.injective (by rw [f.map.apply_symm_apply, f.commutes,
    f.map.apply_symm_apply])

def trans (f : E.Alignment s t) (g : E.Alignment t u) : E.Alignment s u where
  map := f.map.trans g.map
  commutes x a := by simp only [Equiv.trans_apply, f.commutes, g.commutes]

end Alignment

namespace Register

variable (c : E.Register M) (d : E.Register N)

/-- The proposed layout really is a product of the register and environment. -/
theorem product : Function.Bijective (fun x => (c.read x, E.env x)) := by
  constructor
  · intro x y eq
    have same : E.env x = E.env y := congrArg Prod.snd eq
    exact congrArg Subtype.val ((c.bijective _).1
      (a₁ := ⟨x, same⟩) (a₂ := ⟨y, rfl⟩) (congrArg Prod.fst eq))
  · rintro ⟨m, s⟩
    obtain ⟨x, hx⟩ := (c.bijective s).2 m
    exact ⟨x.val, Prod.ext hx x.property⟩

noncomputable def chart : X ≃ M × E.Context := Equiv.ofBijective _ c.product

noncomputable def names (s : E.Context) : E.Fiber s ≃ M := Equiv.ofBijective _ (c.bijective s)

noncomputable def align (s t : E.Context) : E.Alignment s t where
  map := (c.names s).trans (c.names t).symm
  commutes x a := by
    apply (c.names t).injective
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    apply c.stable
    exact ((c.names t).apply_symm_apply ((c.names s) x)).symm

theorem match_read (x : E.Fiber s) (t : E.Context) :
    c.read ((c.align s t).map x).val = c.read x.val :=
  (c.names t).apply_symm_apply _

theorem self (s : E.Context) : c.align s s = Alignment.refl s := by
  ext x
  exact (c.bijective s).1 (c.match_read x s)

theorem align_eq (f : M ≃ N) (same : ∀ x, f (c.read x) = d.read x) (s t : E.Context) :
    c.align s t = d.align s t := by
  apply Alignment.ext
  intro x
  apply (d.bijective t).1
  exact (same _).symm.trans ((congrArg f (c.match_read x t)).trans
    ((same _).trans (d.match_read x t).symm))

/-- Two coordinate systems agree up to a single relabeling if they
agree about how to change context with memory held fixed. -/
theorem relabel (base : E.Context) (ok : ∀ s t, c.align s t = d.align s t) :
    ∃! f : M ≃ N, ∀ x, f (c.read x) = d.read x := by
  let f := (c.names base).symm.trans (d.names base)
  have good (x : X) : f (c.read x) = d.read x := by
    let z : E.Fiber (E.env x) := ⟨x, rfl⟩
    change d.read ((c.align _ base).map z).val = d.read x
    rw [ok]
    exact d.match_read z base
  refine ⟨f, good, fun g hg => Equiv.ext fun m => ?_⟩
  obtain ⟨x, eq⟩ := (c.bijective base).2 m
  exact eq ▸ (hg x.val).trans (good _).symm

end Register

namespace Alignment

variable (base : E.Context) (f : ∀ s, E.Alignment s base)

def label (x : X) : E.Fiber base := (f (E.env x)).map ⟨x, rfl⟩

private theorem label_eq (s : E.Context) (x : E.Fiber s) : label base f x.val = (f s).map x := by
  rcases x with ⟨x, rfl⟩
  rfl

/-- A choice of one alignment per context gives a register. -/
def register : E.Register (E.Fiber base) where
  read := label base f
  bijective s := by
    rw [show (fun x : E.Fiber s => label base f x.val) = (f s).map from funext (label_eq base f s)]
    exact (f s).map.bijective
  stable x y same a := by
    have move (z : X) : label base f (E.move z a) = E.localMove (label base f z) a :=
      (label_eq base f (E.env z) (E.localMove ⟨z, rfl⟩ a)).trans ((f _).commutes _ _)
    rw [move, move, same]

/-- Every individual alignment between distinct contexts can occur in
a global layout, provided all fibers have the same action type. -/
theorem occurs (ok : E.Uniform) (ne : s ≠ t) (a : E.Alignment s t) :
    ∃ c : E.Register (E.Fiber t), c.align s t = a := by
  classical
  let g (u : E.Context) : E.Alignment u t :=
    if h : u = t then h.symm ▸ refl t
    else if e : u = s then e.symm ▸ a else Classical.choice (ok u t)
  have gs : g s = a := by simp [g, ne]
  have gt : g t = refl t := by simp [g]
  let c := register t g
  refine ⟨c, Alignment.ext fun x => ?_⟩
  apply (c.bijective t).1
  change c.read _ = c.read _
  rw [c.match_read]
  change label t g x.val = label t g (a.map x).val
  rw [label_eq, label_eq, gs, gt]
  rfl

end Alignment

variable (E) [Nonempty X]

theorem register_iff : (∃ M : Type, Nonempty (E.Register M)) ↔ E.Uniform := by
  constructor
  · rintro ⟨_, ⟨c⟩⟩ s t
    exact ⟨c.align s t⟩
  · intro ok
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨_, ⟨Alignment.register (E.env x) (fun s => Classical.choice (ok s _))⟩⟩

/-- No alignment ambiguity between distinct fibers is the exact condition.
With one fiber even a large internal symmetry group is harmless. -/
theorem canonical_iff :
    E.Canonical ↔ E.Uniform ∧ ∀ s t : E.Context, s ≠ t → Subsingleton (E.Alignment s t) := by
  constructor
  · rintro ⟨existsReg, unique⟩
    have ok := E.register_iff.mp existsReg
    refine ⟨ok, fun s t ne => ⟨fun a b => ?_⟩⟩
    obtain ⟨c, rfl⟩ := a.occurs ok ne
    obtain ⟨d, rfl⟩ := b.occurs ok ne
    obtain ⟨f, eq, _⟩ := unique _ _ c d
    exact c.align_eq d f eq s t
  · rintro ⟨ok, rigid⟩
    obtain ⟨x⟩ := ‹Nonempty X›
    refine ⟨E.register_iff.mpr ok, fun M N c d => c.relabel d (E.env x) (fun s t => ?_)⟩
    by_cases same : s = t
    · subst t
      rw [c.self, d.self]
    · exact (rigid _ _ same).elim _ _

end EditAction
end Rati.Physics
