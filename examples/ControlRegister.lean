/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlGuarantees
import Rati.Physics.ControlProgram

/-!
# Which register labels are real control opportunities?

A toggle permits two equally good layouts giving incompatible answers
about arbitrary initializations. Another machine cannot prepare any exact
register value but can still implement two uniform external histories.
A redundant latch can increase the inferred replacement menu.
-/

namespace Rati.Physics.RegisterExamples

open EditAction Embedded

abbrev Bits := Bool × Bool

namespace Toggle

def edits : EditAction Bits Bool := ⟨fun x a => (x.1 ^^ a, x.2)⟩

theorem same (x y : Bits) : edits.env x = edits.env y ↔ x.2 = y.2 := by
  constructor
  · obtain ⟨g, eq, _⟩ := (edits.invariant_iff Prod.snd).mp (fun _ _ => rfl)
    exact fun h => (congrFun eq x).symm.trans ((congrArg g h).trans (congrFun eq y))
  · intro h
    have change : ∃ a, edits.move x a = y := by
      exact (by decide : ∀ x y : Bits, x.2 = y.2 → ∃ a, edits.move x a = y) x y h
    obtain ⟨a, rfl⟩ := change
    exact (edits.fixed x a).symm

def plain : edits.Register Bool :=
  edits.registerOf Prod.fst Prod.snd Function.bijective_id same (by decide)

def parity : edits.Register Bool :=
  edits.registerOf (fun x => x.1 ^^ x.2) Prod.snd
    ⟨by unfold Function.Injective; decide, by unfold Function.Surjective; decide⟩ same (by decide)

theorem ambiguous : ¬ edits.Canonical := by
  intro ok
  obtain ⟨f, eq, _⟩ := ok.2 _ _ plain parity
  exact Bool.false_ne_true ((eq (false, false)).symm.trans (eq (false, true)))

def commit (x : Bits) : Bits := (x.1, x.1)

def target (_ : edits.Context) := edits.env (true, true)

theorem force_plain : target ∈ (plain.close commit).available Set.univ 1 := by
  refine ⟨true, trivial, funext fun s => ?_⟩
  obtain ⟨x, rfl⟩ := edits.covers s
  have eq := plain.close_step commit (true, x.2)
  rw [(same (true, x.2) x).mpr rfl] at eq
  exact congrArg Prod.snd eq

theorem fail_parity : target ∉ (parity.close commit).available Set.univ 1 := by
  rintro ⟨m, _, ok⟩
  have eq := parity.close_step commit (false, m)
  have read : parity.read (false, m) = m := Bool.false_xor m
  rw [read] at eq
  have hit : edits.env (false, false) = edits.env (true, true) :=
    (congrArg Prod.snd eq).symm.trans (congrFun ok _)
  exact Bool.false_ne_true ((same _ _).mp hit)

/-- In fact the actual edits can prepare neither arbitrary register.
Every word acts bijectively, so every state is still possible. -/
theorem onto (w : List Bool) : Function.Surjective (edits.execute w) := by
  induction w with
  | nil => exact Function.surjective_id
  | cons b w ih =>
    have one : Function.Surjective (fun x => edits.move x b) :=
      (by decide : ∀ a, ∀ y, ∃ x, edits.move x a = y) b
    exact ih.comp one

theorem only_trivial (D) : edits.Can D ↔ D = Set.univ := by
  constructor
  · rintro ⟨w, h⟩
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, rfl⟩ := onto w x
    exact h y
  · rintro rfl
    exact ⟨[], fun _ => trivial⟩

theorem no_uniform_history : edits.interventions commit = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro f ⟨w, h⟩
  obtain ⟨x, hx⟩ := onto w (false, false)
  obtain ⟨y, hy⟩ := onto w (true, false)
  have eq : edits.env x = edits.env y := by
    rw [← edits.env_execute w x, ← edits.env_execute w y, hx, hy]
    exact (same ..).mpr rfl
  have a := h x 1
  have b := h y 1
  rw [hx, eq] at a
  rw [hy] at b
  exact Bool.false_ne_true ((same _ _).mp (a.trans b.symm))

end Toggle

namespace Partial

/-- Write the first register bit and optionally toggle the other. -/
def edits : EditAction (Bits × Bool) Bits where
  move z a := ((a.1, z.1.2 ^^ a.2), z.2)

def step (z : Bits × Bool) : Bits × Bool := (z.1, z.1.1)

theorem same (x y : Bits × Bool) : edits.env x = edits.env y ↔ x.2 = y.2 := by
  constructor
  · obtain ⟨g, eq, _⟩ := (edits.invariant_iff Prod.snd).mp (fun _ _ => rfl)
    exact fun h => (congrFun eq x).symm.trans ((congrArg g h).trans (congrFun eq y))
  · intro h
    obtain ⟨a, rfl⟩ :=
      (by decide : ∀ x y, x.2 = y.2 → ∃ a, edits.move x a = y) x y h
    exact (edits.fixed x a).symm

theorem no_setting : ¬ Nonempty edits.Setting := by
  let x : Bits × Bool := ((false, false), false)
  let y : Bits × Bool := ((false, true), false)
  have survives (w : List Bits) (a b) (ne : a.1.2 ≠ b.1.2) :
      (edits.execute w a).1.2 ≠ (edits.execute w b).1.2 := by
    induction w generalizing a b with
    | nil => exact ne
    | cons z w ih =>
      exact ih (edits.move a z) (edits.move b z)
        ((by decide : ∀ p q r : Bool, p ≠ q → (p ^^ r) ≠ (q ^^ r)) _ _ _ ne)
  intro h
  obtain ⟨w, eq⟩ := edits.setting_iff_pairs.mp h x y ((same ..).mpr rfl)
  exact survives w x y Bool.false_ne_true (congrArg (fun p => p.1.2) eq)

/-- Leave the context alone at time zero, then keep showing b. -/
def display (b : Bool) : ℕ → edits.Context → edits.Context
  | 0, s => s
  | _ + 1, _ => edits.env ((false, false), b)

theorem can_display (b : Bool) : display b ∈ edits.interventions step := by
  have showBit (x : Bits × Bool) (n : ℕ) :
      history step x (n + 1) = (x.1, x.1.1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [history_succ, ih]; rfl
  refine ⟨[(b, false)], fun x n => ?_⟩
  cases n with
  | zero => exact edits.env_execute _ _
  | succ n =>
    rw [observe, showBit, display]
    exact (same _ _).mpr rfl

theorem distinct : display false ≠ display true :=
  fun h => Bool.false_ne_true ((same _ _).mp
    (congrFun (congrFun h 1) (edits.env ((false, false), false))))

end Partial

namespace Redundant

/-- The second register bit records the external state but never influences
a write. Discarding it preserves every probe and every external history. -/
def latch : ClosedSystem Bits Bool := ⟨fun z => ((z.1.1, z.2), z.1.1)⟩
def plain : ClosedSystem Bool Bool := ⟨fun z => (z.1, z.1)⟩

theorem reduction : latch.Reduction plain Prod.fst :=
  ⟨fun b => ⟨(b, false), rfl⟩, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A replacement table can read that bit's input and immediately
write it back. The smaller presentation is blind. -/
theorem gap : latch.induced.Implements 1 id ∧ ¬ plain.induced.Implements 1 id := by
  refine ⟨⟨.step (fun o => ((o (false, false)).2, false)) (fun _ => .done), rfl⟩, ?_⟩
  rintro ⟨p, eq⟩
  have same : p.run plain.induced false = p.run plain.induced true := by
    cases p with
    | step _ _ => rfl
  rw [eq] at same
  exact Bool.false_ne_true same

end Redundant

namespace Shift

/-- A two-place shift register and one uneditable context bit. -/
def edits : EditAction (Bits × Bool) Bool where
  move z a := ((z.1.2, a), z.2)

theorem write (m : Bits) (z : Bits × Bool) :
    edits.execute [m.1, m.2] z = (m, z.2) := rfl

theorem same (x y : Bits × Bool) : edits.env x = edits.env y ↔ x.2 = y.2 := by
  constructor
  · obtain ⟨g, eq, _⟩ := (edits.invariant_iff Prod.snd).mp (fun _ _ => rfl)
    exact fun h => (congrFun eq x).symm.trans ((congrArg g h).trans (congrFun eq y))
  · intro eq
    rw [← edits.env_execute [y.1.1, y.1.2] x, write, eq]

def layout : edits.Register Bits :=
  edits.registerOf Prod.fst Prod.snd Function.bijective_id same (by decide)

theorem canonical : edits.Canonical := by
  refine (edits.canonical_iff_faithful (fun z => (layout.ready_iff z).mpr ?_)).mpr
    layout.faithful
  exact ⟨[z.1.1, z.1.2], fun _ => rfl⟩

def goal : Finset (Bits × Bool) := {((true, false), false), ((true, false), true)}

#guard edits.prepare? [false, true] goal == some [true, false]
#guard edits.prepare? [false, true] {((true, false), false)} == none
#guard (edits.strongest [false, true]).card == 4

-- The length assertion is about all words, including longer unseen ones.
theorem shortest : ∀ w, (∀ x, edits.execute w x ∈ goal) → 2 ≤ w.length :=
  (edits.prepare_some [false, true] (by decide) goal [true, false] (by decide)).2

end Shift

namespace Partial

def commands : List Bits := [(false, false), (false, true), (true, false), (true, true)]

-- The second register bit cannot be erased. The two minimal images
-- retain it and the context bit in every possible combination.
#guard let images := edits.strongest commands
  images.card == 2 && decide (∀ U ∈ images, U.card = 4)

-- The register can enforce a constant from the next tick onward for
-- both starting contexts. No word can make the context alternate forever.
#guard edits.program? step Prod.snd (fun _ => true) commands == some [(true, false)]
#guard edits.program? step Prod.snd Bool.not commands == none

theorem cannot_alternate : ¬ ∃ w, edits.Realizes step Prod.snd Bool.not w :=
  (edits.program_none step Prod.snd Bool.not commands (fun _ _ => rfl) (by decide)).mp
    (by decide)

end Partial

namespace Collision

/-- Global labels may tell a writer to do different things in each
context. Here any two answers can be chosen independently. -/
def edits : EditAction Bits Bits :=
  ⟨fun x a => (if x.2 then a.2 else a.1, x.2)⟩

private theorem same (x y : Bits) : edits.env x = edits.env y ↔ x.2 = y.2 := by
  constructor
  · obtain ⟨g, eq, _⟩ := (edits.invariant_iff Prod.snd).mp (fun _ _ => rfl)
    exact fun h => (congrFun eq x).symm.trans ((congrArg g h).trans (congrFun eq y))
  · intro h
    have eq : edits.move x (y.1, y.1) = y := by simp [edits, h]
    exact (edits.fixed x (y.1, y.1)).symm.trans (congrArg edits.env eq)

private theorem reset (a : Bits) : edits.Reset [a] := by
  intro x y eq
  change edits.move x a = edits.move y a
  change ((if x.2 then a.2 else a.1), x.2) = ((if y.2 then a.2 else a.1), y.2)
  rw [(same x y).mp eq]

theorem ready (x : Bits) : edits.Ready x := by
  obtain ⟨r, pass⟩ := (edits.reset_iff _).mp (reset (x.1, x.1))
  refine ⟨r, (pass x).symm.trans ?_⟩
  simp [EditAction.execute, edits]

/-- Every state is preparable. But writing constant false and copying
the context give the same result only in the false context. -/
theorem no_register : ¬ ∃ M : Type, Nonempty (edits.Register M) := by
  rintro ⟨_, ⟨c⟩⟩
  obtain ⟨p, a⟩ := (edits.reset_iff _).mp (reset (false, false))
  obtain ⟨q, b⟩ := (edits.reset_iff _).mp (reset (false, true))
  have eq : p = q := c.faithful (edits.env (false, false))
    ((a (false, false)).symm.trans (b (false, false)))
  subst q
  exact Bool.false_ne_true (congrArg Prod.fst ((a (false, true)).trans (b (false, true)).symm))

end Collision
end Rati.Physics.RegisterExamples
