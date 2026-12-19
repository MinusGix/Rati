/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlResettable

/-!
# When can local control be represented by choosing a value?

The strongest attainable sets may overlap. Exactly when distinct ones
are disjoint, all guarantees are explained by writing a single value
of the finest resettable quotient, leaving its whole fiber possible.
If they overlap, no function of the physical state can do this.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A V : Type} (E : EditAction X A)

/-- Distinct minimum images are disjoint. Transient points are allowed. -/
def Separated : Prop := ∀ D B, E.MinimalImage D → E.MinimalImage B →
  ∀ x, x ∈ D → x ∈ B → D = B

/-- A readout accounts for precisely the postconditions that can be
ensured by a word, using only the values one can actually write. -/
def Captures (read : X → V) : Prop :=
  ∀ D, E.Can D ↔ ∃ m ∈ E.writes read, ∀ x, read x = m → x ∈ D

variable {E} {read : X → V} {B D : Set X}

theorem Captures.fiber (all : E.Captures read) (ok : E.MinimalImage D) :
    ∃ m ∈ E.writes read, D = {x | read x = m} := by
  obtain ⟨m, hw, hit⟩ := (all D).mp ok.1
  have sub : {x | read x = m} ⊆ D := fun x => hit x
  exact ⟨m, hw, Set.Subset.antisymm (ok.2 _ sub hw) sub⟩

/-- The necessity result requires neither stability of the readout nor
finiteness. -/
theorem Captures.separated (all : E.Captures read) : E.Separated := by
  intro D B d b x hx hy
  obtain ⟨m, _, rfl⟩ := all.fiber d
  obtain ⟨n, _, rfl⟩ := all.fiber b
  have same : m = n := Eq.trans (Eq.symm hx) hy
  rw [same]

theorem Separated.saturated (sep : E.Separated) (ok : E.MinimalImage D)
    {x y : X} (hx : x ∈ D) (same : E.code x = E.code y) : y ∈ D := by
  have joined := E.code_eq.mp same
  clear same
  suffices ∀ a b, Relation.EqvGen E.together a b → (a ∈ D ↔ b ∈ D) from
    (this _ _ joined).mp hx
  intro a b h
  induction h with
  | rel a b e =>
    obtain ⟨B, min, ha, hb⟩ := e
    exact ⟨fun d => (sep D B ok min a d ha).symm ▸ hb,
      fun d => (sep D B ok min b d hb).symm ▸ ha⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

theorem Separated.fiber (sep : E.Separated) (ok : E.MinimalImage D) {x : X} (hx : x ∈ D) :
    D = {y | E.code y = E.code x} := by
  ext y
  exact ⟨fun hy => E.code_same ok hy hx, fun eq => sep.saturated ok hx (Eq.symm eq)⟩

variable [Finite X] [Nonempty X]

theorem Separated.captures (sep : E.Separated) : E.Captures E.code := by
  intro D
  constructor
  · intro can
    obtain ⟨B, sub, b⟩ := (E.can_iff_minimal D).mp can
    obtain ⟨w, ok⟩ := b.1
    obtain ⟨a⟩ := ‹Nonempty X›
    exact ⟨E.code (E.execute w a), ⟨w, fun y => E.code_same b (ok y) (ok a)⟩,
      fun x eq => sub (sep.saturated b (ok a) eq.symm)⟩
  · rintro ⟨m, ⟨w, ok⟩, sub⟩
    exact ⟨w, fun x => sub _ (ok x)⟩

variable (E)

theorem code_captures_iff : E.Captures E.code ↔ E.Separated :=
  ⟨Captures.separated, Separated.captures⟩

theorem captures_iff :
    (∃ (V : Type) (read : X → V), E.Captures read) ↔ E.Separated :=
  ⟨fun ⟨_, _, c⟩ => c.separated, fun h => ⟨_, _, h.captures⟩⟩

/-- Reconstruct every attainable history on the original state space.
The ordinary step can consult the full state, including residual data. -/
theorem intervention_iff_code (sep : E.Separated) (step : X → X)
    (f : ℕ → E.Context → E.Context) :
    f ∈ E.interventions step ↔ ∃ m ∈ E.writes E.code,
      ∀ x, E.code x = m → ∀ n, E.observe step x n = f n (E.env x) := by
  rw [E.mem_interventions, sep.captures]
  rfl

/-- The actual writable values are precisely those whose fibers are
strongest guarantees, provided distinct strongest guarantees are disjoint. -/
theorem writes_code_iff (sep : E.Separated) (c : E.Code) :
    c ∈ E.writes E.code ↔ E.MinimalImage {x | E.code x = c} := by
  refine ⟨fun can => ?_, fun ok => ok.1⟩
  obtain ⟨B, sub, h⟩ := (E.can_iff_minimal {x | E.code x = c}).mp can
  obtain ⟨z⟩ := ‹Nonempty X›
  obtain ⟨w, ok⟩ := h.1
  have eq : E.code (E.execute w z) = c := sub (ok z)
  rw [← eq, ← sep.fiber h (ok z)]
  exact h

end Rati.Physics.EditAction
