/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlWritableFeedback
public import Rati.Physics.ControlMarkProduct
public import Rati.Physics.ControlHorizon

/-!
# The strongest guarantees of embedded feedback

A finite-horizon circuit can serve as one intervention. The monoid of
these interventions has the same whole-state transformations as the
circuits, because a finite sequence of circuit runs can itself be
implemented by one circuit with a clock. Thus all the minimum-image
and decomposition results apply directly to adaptive interventions.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X O A : Type} (E : EditAction X A) (sense : X → O)

/-- Choose a design and a duration once, with one sensor shared across
the entire run. The duration is finite but need not be fixed in advance
across different interventions. -/
def adaptive : EditAction X (E.feedback sense).Effect := ⟨fun x f => f.act x⟩

theorem adaptive_execute (w : List (E.feedback sense).Effect) :
    (E.adaptive sense).execute w = w.prod.act := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    exact funext fun s => congrFun ih (f.act s)

theorem adaptive_iff (f : X → X) :
    (∃ w, (E.adaptive sense).execute w = f) ↔ ∃ n, (E.feedback sense).Implements n f := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [adaptive_execute]
    exact w.prod.possible
  · rintro ⟨n, ok⟩
    exact ⟨[⟨f, n, ok⟩], rfl⟩

theorem adaptive_plan (w : List (E.feedback sense).Effect) :
    ∃ n, ∃ p : Plan O A n, p.run (E.feedback sense) = (E.adaptive sense).execute w :=
  (E.adaptive_iff sense _).mp ⟨w, rfl⟩

theorem adaptive_can_iff (D : Set X) :
    (E.adaptive sense).Can D ↔
      ∃ n, (E.feedback sense).Can (fun _ x => x ∈ D) n id Set.univ := by
  rw [Plant.ever_iff_effect]
  constructor
  · rintro ⟨w, ok⟩
    exact ⟨w.prod, fun x _ => by rw [← adaptive_execute]; exact ok x⟩
  · rintro ⟨f, ok⟩
    exact ⟨[f], fun x => ok x trivial⟩

/-- Link the image semantics to the original physical model. -/
theorem adaptive_circuit_iff [Nonempty A] (D : Set X) :
    (E.adaptive sense).Can D ↔ ∃ n, ∃ (M : Type) (C : Circuit M O A),
      ∀ x, (atTime (E.feedback sense) C x n).plant ∈ D := by
  simp only [adaptive_can_iff, Plant.can_iff_circuit, Set.mem_univ, id_eq, forall_true_left]

theorem adaptive_word (u : List A) :
    ∃ w, (E.adaptive sense).execute w = E.execute u := by
  obtain ⟨p, eq⟩ := fixed_word (E := E) (read := sense) u rfl
  exact (E.adaptive_iff sense _).mpr ⟨_, p, eq⟩

theorem adaptive_of_can {D : Set X} (ok : E.Can D) : (E.adaptive sense).Can D := by
  obtain ⟨u, hit⟩ := ok
  obtain ⟨w, eq⟩ := E.adaptive_word sense u
  exact ⟨w, fun x => by rw [eq]; exact hit x⟩

/-- While goals may change, the invariant contexts inferred from the
physical edits are unchanged by allowing any feedback controller. -/
theorem adaptive_context (x y : X) :
    (E.adaptive sense).env x = (E.adaptive sense).env y ↔ E.env x = E.env y := by
  have stays {n} (p : Plan O A n) (s) :
      E.env (p.run (E.feedback sense) s) = E.env s := by
    induction p generalizing s with
    | done => rfl
    | step send next ih => exact (ih _ _).trans (E.fixed _ _)
  have cond (s) (f : (E.feedback sense).Effect) :
      E.env ((E.adaptive sense).move s f) = E.env s := by
    obtain ⟨_, p, eq⟩ := f.possible
    exact (congrArg E.env (congrFun eq s).symm).trans (stays p s)
  obtain ⟨g, rule, _⟩ := ((E.adaptive sense).invariant_iff E.env).mp cond
  have back (s a) : (E.adaptive sense).env (E.move s a) = (E.adaptive sense).env s := by
    obtain ⟨w, eq⟩ := E.adaptive_word sense [a]
    exact (congrArg (E.adaptive sense).env (congrFun eq s).symm).trans
      ((E.adaptive sense).env_execute _ _)
  obtain ⟨r, undo, _⟩ := (E.invariant_iff (E.adaptive sense).env).mp back
  exact ⟨fun eq => (congrFun rule _).symm.trans ((congrArg g eq).trans (congrFun rule _)),
    fun eq => (congrFun undo _).symm.trans ((congrArg r eq).trans (congrFun undo _))⟩

/-- The sensor gives no new attainable postcondition. -/
def SameGoals : Prop := ∀ D, (E.adaptive sense).Can D ↔ E.Can D

variable [Finite X]

theorem adaptive_product : (E.adaptive sense).onMarks.actions.HasProduct :=
  (E.adaptive sense).marks_product

/-- Exact criterion. A feedback plan may change a strongest guarantee,
but must always send it to another strongest guarantee of the blind edits. -/
theorem sameGoals_iff : E.SameGoals sense ↔
    ∀ (b : E.Mark) (n) (p : Plan O A n), E.MinimalImage (p.run (E.feedback sense) '' b.val) := by
  constructor
  · intro same b n p
    have eq (D) : (E.adaptive sense).MinimalImage D ↔ E.MinimalImage D := by
      simp only [MinimalImage, same _]
    exact (eq _).mp (((eq b.val).mpr b.property).follow [Plant.Effect.ofPlan _ p])
  · intro closed D
    refine ⟨?_, E.adaptive_of_can sense⟩
    rintro ⟨w, ok⟩
    obtain ⟨b⟩ := E.mark_nonempty
    obtain ⟨n, p, eq⟩ := E.adaptive_plan sense w
    apply (E.can_iff_minimal _).mpr
    refine ⟨_, ?_, closed b n p⟩
    rintro _ ⟨x, _, rfl⟩
    rw [eq]
    exact ok x

/-- A sensor factoring through the finest resettable readout cannot
improve any physical guarantee, even using a controller with full recall.
The observation need not itself be autonomous. -/
theorem sameGoals_of_code (coarse : ∃ g, g ∘ E.code = sense) : E.SameGoals sense := by
  obtain ⟨g, rfl⟩ := coarse
  apply (E.sameGoals_iff _).mpr
  intro b n p
  by_cases empty : b.val = ∅
  · rw [empty, Set.image_empty]
    exact empty ▸ b.property
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr empty
  obtain ⟨u, _, eq⟩ := E.code_stable.trace g p (E.code x)
  have agree := Set.EqOn.image_eq (s := b.val)
    (f₁ := p.run (E.feedback (g ∘ E.code))) (f₂ := E.execute u)
    (fun y hy => eq _ (E.code_same b.property hy hx))
  rw [agree]
  exact b.property.follow u

end Rati.Physics.EditAction
