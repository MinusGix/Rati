/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.DecisionMemory
import Rati.Learning.DecisionStorage

/-!
# Learning a decision memory from evidence

The record arrives before the query. A correct plan must work for
every later query with the corresponding local observation. The
ordinary cell criterion is recovered for deterministic records.
-/

noncomputable section
namespace Rati.Physics.DecisionTask
open Rati.Learning Channel JointOverlap

variable {E Q O A M : Type} {Y : ℕ → Type} [∀ n, Fintype (Y n)]
  (T : DecisionTask Q E O A) (F : ∀ n, Channel E (Y n) ℝ)

/-- A contingent plan works in this context against every later query. -/
def goodPlan (i : E) (d : Q → O → A) :=
  ∀ q, T.accepts q i (d q (T.see.run q i))

/-- Vanishing probability of issuing a plan that could fail on any query. -/
def Learnable := JointOverlap.Works T.goodPlan F

variable [Finite E] [Nonempty E]

/-- Each jointly persistent group replaces one cell of the old criterion.
The query, local observation and answer spaces may be infinite. -/
theorem learnable_iff :
    T.Learnable F ↔ ∀ S, Persists F S → ∀ q o,
      ∃ a, ∀ i ∈ S, T.see.run q i = o → T.accepts q i a := by
  rw [Learnable, criterion]
  constructor
  · intro h S l q o
    obtain ⟨d, a⟩ := h S l
    refine ⟨d q o, fun i k e => ?_⟩
    rw [← e]
    exact a i k q
  intro h S l
  choose d a using h S l
  exact ⟨d, fun i k q => a q _ i k rfl⟩

theorem learned_store [Fintype M] [DecidableEq M] [Nonempty A] (store : E → M) :
    T.Learnable (fun _ => Channel.ofDet store) ↔ T.Works store := by
  classical
  let _ := Fintype.ofFinite E
  have v (i m) : 0 < Channel.ofDet store (R := ℝ) i m ↔ store i = m := by
    rw [ofDet_apply]
    split <;> simp_all [eq_comm]
  have p (S : Finset E) (h : S.Nonempty) :
      Persists (fun _ => Channel.ofDet store (R := ℝ)) S ↔ ∃ m, ∀ i ∈ S, store i = m := by
    rw [fixed, positive _ h]
    simp only [v]
  rw [learnable_iff, works_iff_cells]
  constructor
  · intro h m q o
    let S := Finset.univ.filter fun i => store i = m
    by_cases e : S.Nonempty
    · obtain ⟨a, b⟩ := h S ((p S e).mpr
        ⟨m, fun i k => (Finset.mem_filter.mp k).2⟩) q o
      exact ⟨a, fun i k => b i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k⟩)⟩
    exact ⟨Classical.arbitrary A, fun i k =>
      (e ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k⟩⟩).elim⟩
  intro h S l q o
  obtain ⟨m, e⟩ := (p _ l.nonempty).mp l
  obtain ⟨a, b⟩ := h m q o
  exact ⟨a, fun i k => b i (e i k)⟩

omit [Finite E] [Nonempty E] in
theorem retained [Fintype M] {G : ∀ n, Channel (Y n) M ℝ}
    (k : Retains F G) (h : T.Learnable F) :
    T.Learnable (fun n => (G n).comp (F n)) := k _ h

end Rati.Physics.DecisionTask
