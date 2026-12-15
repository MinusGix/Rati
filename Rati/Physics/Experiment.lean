/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Choose

/-!
# What can a physical experiment distinguish?

An intervention may install a shared source, alter a wire, or change a growth condition.
The context contains whatever is held fixed across these alternatives. The readout can
be a full history, a local signal, or a projection chosen for a particular question.
-/

@[expose] public section

namespace Rati.Physics

/-- A deterministic experiment. Random seeds can be part of the context. -/
structure Experiment (I E O : Type) where
  run : I → E → O

namespace Experiment

variable {I J E O P A : Type} (X : Experiment I E O)

/-- Choose a readout. This operation does not change what is installed. -/
def observe (f : O → P) : Experiment I E P := ⟨fun i e => f (X.run i e)⟩

/-- Choose which interventions are available, including a single passive setting. -/
def restrict (install : J → I) : Experiment J E O := ⟨fun j => X.run (install j)⟩

/-- Everything observable in a fixed context under this family of interventions. -/
def response (e : E) : I → O := fun i => X.run i e

/-- Exact prediction from a summary of the context, across all allowed interventions. -/
def Sufficient (view : E → A) : Prop := Function.FactorsThrough X.response view

/-- A sufficient summary admits a single decoder for all interventions.
The decoder need only be meaningful on realizable summaries. -/
theorem sufficient_iff_decoder [Nonempty O] (view : E → A) :
    X.Sufficient view ↔ ∃ decode : A → I → O, ∀ i e, decode (view e) i = X.run i e := by
  unfold Sufficient
  rw [Function.factorsThrough_iff]
  constructor
  · rintro ⟨decode, h⟩
    exact ⟨decode, fun i e => (congrFun (congrFun h e) i).symm⟩
  · rintro ⟨decode, h⟩
    exact ⟨decode, funext fun e => funext fun i => (h i e).symm⟩

theorem Sufficient.refine {X : Experiment I E O} {view : E → A} {finer : E → P}
    (h : X.Sufficient view) (hview : Function.FactorsThrough view finer) :
    X.Sufficient finer :=
  fun _ _ he => h (hview he)

theorem Sufficient.observe {X : Experiment I E O} {view : E → A}
    (h : X.Sufficient view) (f : O → P) : (X.observe f).Sufficient view :=
  fun _ _ he => funext fun i => congrArg f (congrFun (h he) i)

theorem Sufficient.restrict {X : Experiment I E O} {view : E → A}
    (h : X.Sufficient view) (install : J → I) : (X.restrict install).Sufficient view :=
  fun _ _ he => funext fun j => congrFun (h he) (install j)

/-- Well-founded adaptive experiments with reset. Each query starts from the same context.
The next intervention can depend on all earlier answers. -/
inductive Test (I O A : Type) where
  | done (result : A)
  | ask (i : I) (next : O → Test I O A)

def conduct (e : E) : Test I O A → A
  | .done a => a
  | .ask i next => conduct e (next (X.run i e))

theorem conduct_eq {e e' : E} (h : X.response e = X.response e') (t : Test I O A) :
    X.conduct e t = X.conduct e' t := by
  induction t with
  | done => rfl
  | ask i next ih =>
    have hi : X.run i e = X.run i e' := congrFun h i
    rw [conduct, conduct, hi]
    exact ih _

/-- A distinguishing adaptive experiment always has a single-query witness.
This is pairwise distinguishability, with no bound on the work to find the witness. -/
theorem response_eq_iff_tests (e e' : E) :
    X.response e = X.response e' ↔
      ∀ t : Test I O Bool, X.conduct e t = X.conduct e' t := by
  classical
  refine ⟨fun h => X.conduct_eq h, fun h => funext fun i => ?_⟩
  have ht := h (.ask i fun o => .done (decide (o = X.run i e')))
  simpa [conduct, response] using ht

/-- A fixed menu determines the requested fact if agreement on that menu suffices. -/
def Determines (menu : Finset I) (fact : E → A) : Prop :=
  ∀ e e', (∀ i ∈ menu, X.run i e = X.run i e') → fact e = fact e'

/-- With finitely many possible answers, the set of probes across all branches is finite. -/
theorem conduct_determined [Finite O] (test : Test I O A) :
    ∃ menu, X.Determines menu (fun e => X.conduct e test) := by
  classical
  let := Fintype.ofFinite O
  induction test with
  | done a => exact ⟨∅, fun _ _ _ => rfl⟩
  | ask i next ih =>
    choose menus h using ih
    refine ⟨insert i (Finset.univ.biUnion menus), fun e e' agree => ?_⟩
    simp only [conduct, agree i (Finset.mem_insert_self _ _)]
    apply h (X.run i e') e e'
    intro j hj
    exact agree j (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hj⟩))

/-- Build the test on a set of reachable contexts. Conditioning a branch
on the answer to its first query reduces the remaining menu by one. -/
private theorem test_of_menu [Nonempty A] (fact : E → A) (menu : Finset I)
    (reachable : E → Prop)
    (h : ∀ e e', reachable e → reachable e' →
      (∀ i ∈ menu, X.run i e = X.run i e') → fact e = fact e') :
    ∃ t : Test I O A, ∀ e, reachable e → X.conduct e t = fact e := by
  classical
  induction menu using Finset.induction_on generalizing reachable with
  | empty =>
    by_cases he : ∃ e, reachable e
    · obtain ⟨e, he⟩ := he
      exact ⟨.done (fact e), fun e' he' => h e e' he he' (by simp)⟩
    · exact ⟨.done (Classical.arbitrary A), fun e h' => (he ⟨e, h'⟩).elim⟩
  | @insert i rest _ ih =>
    have sub : ∀ o : O, ∃ t : Test I O A,
        ∀ e, reachable e ∧ X.run i e = o → X.conduct e t = fact e := by
      intro o
      apply ih
      rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩ eq
      apply h a b ha hb
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ea.trans eb.symm
      · exact eq j hj
    choose ts hs using sub
    exact ⟨.ask i ts, fun e he => hs _ e ⟨he, rfl⟩⟩

/-- For a finite answer alphabet, adaptive reset queries recover a fact exactly
when some fixed finite menu determines it. Query counts and computational costs
can still differ. The default result handles unreachable branches. -/
theorem testable_iff_finset [Finite O] [Nonempty A] (fact : E → A) :
    (∃ t : Test I O A, ∀ e, X.conduct e t = fact e) ↔ ∃ menu, X.Determines menu fact := by
  classical
  constructor
  · rintro ⟨t, ht⟩
    rw [← funext ht]
    exact X.conduct_determined t
  · rintro ⟨menu, h⟩
    obtain ⟨t, ht⟩ := X.test_of_menu fact menu (fun _ => True) (fun e e' _ _ => h e e')
    exact ⟨t, fun e => ht e trivial⟩

end Experiment

/-- A deterministic trajectory with a distinguished initial boundary. -/
def history {S : Type} (step : S → S) (s : S) (t : ℕ) : S := step^[t] s

@[simp] theorem history_zero {S : Type} (step : S → S) (s : S) :
    history step s 0 = s := rfl

theorem history_succ {S : Type} (step : S → S) (s : S) (t : ℕ) :
    history step s (t + 1) = step (history step s t) :=
  Function.iterate_succ_apply' step t s

/-- Static local equations plus an initial condition specify exactly the executed history. -/
theorem history_iff {S : Type} (step : S → S) (s : S) (x : ℕ → S) :
    x = history step s ↔ x 0 = s ∧ ∀ t, x (t + 1) = step (x t) := by
  constructor
  · rintro rfl
    exact ⟨rfl, history_succ step s⟩
  · rintro ⟨h0, hs⟩
    funext t
    induction t with
    | zero => exact h0
    | succ t ih => rw [hs, ih, history_succ]

/-- Install before advancing time. The interface may change the initial state at many sites. -/
def dynamics {S I E : Type} (step : S → S) (install : I → E → S) :
    Experiment I E (ℕ → S) :=
  ⟨fun i e => history step (install i e)⟩

/-- A map commuting with installation and one physical step commutes with every deployed
history. This obligation includes interventions that lead away from the passive trajectory. -/
theorem dynamics_map {S T I E : Type} {f : S → S} {g : T → T}
    {install : I → E → S} {deploy : I → E → T} (project : S → T)
    (hstep : Function.Semiconj project f g)
    (hinit : ∀ i e, project (install i e) = deploy i e) (i : I) (e : E) :
    project ∘ (dynamics f install).run i e = (dynamics g deploy).run i e := by
  apply (history_iff g (deploy i e) _).mpr
  refine ⟨hinit i e, fun t => ?_⟩
  change project (history f (install i e) (t + 1)) = g (project (history f (install i e) t))
  rw [history_succ, hstep.eq]

end Rati.Physics
