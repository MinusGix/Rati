/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMenu
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Implementability with a bounded register and no external clock

The register at the start can carry a request or a record of earlier
interaction. One stationary transition table serves every case and time.
There is an exact criterion in terms of labelling physical paths. For finite
register and command alphabets, every failure has a finite witness even when
the possible readings and the set of deadlines are infinite.
-/

@[expose] public section

namespace Rati.Physics.Embedded

open ControlFactors

variable {S O A I M : Type} {V : I → Type}

/-- The changing register is not part of the code. -/
abbrev Table (M O A : Type) := M → O → A × M

namespace Plant

variable (P : Plant S O A)

/-- No fresh installation between the first command and the last one. -/
def result (code : Table M O A) (m : M) (s : S) (n : ℕ) : S :=
  (atTime P ⟨m, code⟩ s n).plant

/-- An actual run starting now computes this result from the current
register and the current plant, without resetting either one. -/
theorem continue_result (C : Circuit M O A) (s : S) (t n : ℕ) :
    P.result C.tick (atTime P C s t).memory (atTime P C s t).plant n =
      (atTime P C s (t + n)).plant := by
  rw [result, ← Plan.run_unroll]
  exact Plan.continue_run P C s t n

variable (boot : I → M) (start : I → S) (deadline : I → ℕ) (goal : I → S → Prop)

/-- Synthesis with specified register contents and exactly one table.
Neither the case index nor the deadline is an input to that table. -/
def WithMemory (D : Set I) : Prop :=
  ∃ code : Table M O A, ∀ i ∈ D, goal i (P.result code (boot i) (start i) (deadline i))

/-- Free choice of commands per trajectory, subject only to physical laws. -/
def Paths (D : Set I) (state : I → ℕ → S) (send : I → ℕ → A) : Prop :=
  ∀ i ∈ D, state i 0 = start i ∧ goal i (state i (deadline i)) ∧
    ∀ t < deadline i, state i (t + 1) = P.advance (state i t) (send i t)

/-- A labelling of visits by register values. All equal local inputs must
prescribe the same output *and* the same next label, including across times. -/
def Labels (D : Set I) (state : I → ℕ → S) (send : I → ℕ → A) (reg : I → ℕ → M) : Prop :=
  (∀ i ∈ D, reg i 0 = boot i) ∧
    ∀ i ∈ D, ∀ t < deadline i, ∀ j ∈ D, ∀ u < deadline j,
      reg i t = reg j u → P.sense (state i t) = P.sense (state j u) →
        (send i t, reg i (t + 1)) = (send j u, reg j (u + 1))

/-- One local rule can constrain each table entry, for example by requiring
a previously executed instruction to retain its actual value. -/
def Under (rule : M → O → A × M → Prop) (D : Set I) : Prop :=
  ∃ code : Table M O A, (∀ m o, rule m o (code m o)) ∧
    ∀ i ∈ D, goal i (P.result code (boot i) (start i) (deadline i))

variable (rule : M → O → A × M → Prop)

private theorem table_of_labels (total : ∀ m o, ∃ v, rule m o v) {D : Set I} {state : I → ℕ → S}
    {send : I → ℕ → A} {reg : I → ℕ → M} (labels : P.Labels boot deadline D state send reg)
    (ok : ∀ i ∈ D, ∀ t < deadline i,
      rule (reg i t) (P.sense (state i t)) (send i t, reg i (t + 1))) :
    ∃ code : Table M O A, (∀ m o, rule m o (code m o)) ∧ ∀ i ∈ D, ∀ t < deadline i,
      code (reg i t) (P.sense (state i t)) = (send i t, reg i (t + 1)) := by
  have fill (m : M) (o : O) : ∃ v : A × M, rule m o v ∧ ∀ i ∈ D, ∀ t < deadline i,
      reg i t = m → P.sense (state i t) = o → v = (send i t, reg i (t + 1)) := by
    by_cases seen : ∃ i ∈ D, ∃ t < deadline i, reg i t = m ∧ P.sense (state i t) = o
    · obtain ⟨i, hi, t, ht, rfl, rfl⟩ := seen
      exact ⟨_, ok i hi t ht, fun j hj u hu hr ho =>
        labels.2 i hi t ht j hj u hu hr.symm ho.symm⟩
    · obtain ⟨v, hv⟩ := total m o
      exact ⟨v, hv, fun i hi t ht hr ho => (seen ⟨i, hi, t, ht, hr, ho⟩).elim⟩
  choose code law run using fill
  exact ⟨code, law, fun i hi t ht => run _ _ i hi t ht rfl rfl⟩

/-- Exact implementation criterion with no quantification over programs on
the right. A command chosen using the hidden case must admit consistent labels. -/
theorem under_iff (total : ∀ m o, ∃ v, rule m o v) (D : Set I) :
    P.Under boot start deadline goal rule D ↔
      ∃ state send reg, P.Paths start deadline goal D state send ∧
        P.Labels boot deadline D state send reg ∧
        ∀ i ∈ D, ∀ t < deadline i,
          rule (reg i t) (P.sense (state i t)) (send i t, reg i (t + 1)) := by
  constructor
  · rintro ⟨code, law, h⟩
    let C (i) : Circuit M O A := ⟨boot i, code⟩
    let run (i t) := atTime P (C i) (start i) t
    have written (i t) : (run i (t + 1)).memory =
        (code (run i t).memory (P.sense (run i t).plant)).2 := by
      simp only [run, atTime_succ, step, code_fixed, C]
    refine ⟨fun i t => (run i t).plant, fun i => output P (C i) (start i),
      fun i t => (run i t).memory, ?_, ⟨fun _ _ => rfl, ?_⟩, ?_⟩
    · exact fun i hi => ⟨rfl, h i hi, fun t _ => plant_next P (C i) _ t⟩
    · intro i _ t _ j _ u _ hr ho
      change ((code (run i t).memory (P.sense (run i t).plant)).1, _) =
        ((code (run j u).memory (P.sense (run j u).plant)).1, _)
      simp only [written] at hr ho ⊢
      rw [hr, ho]
    · intro i _ t _
      dsimp only
      rw [written]
      exact law _ _
  · rintro ⟨state, send, reg, paths, labels, ok⟩
    obtain ⟨code, law, implements⟩ := P.table_of_labels boot deadline rule total labels ok
    refine ⟨code, law, fun i hi => ?_⟩
    let C : Circuit M O A := ⟨boot i, code⟩
    have trace (t : ℕ) (ht : t ≤ deadline i) :
        (atTime P C (start i) t).plant = state i t ∧
        (atTime P C (start i) t).memory = reg i t := by
      induction t with
      | zero => exact ⟨(paths i hi).1.symm, (labels.1 i hi).symm⟩
      | succ t ih =>
        obtain ⟨s, m⟩ := ih (by omega)
        rw [atTime_succ]
        simp only [step, code_fixed, s, m, show C.tick = code from rfl, implements i hi t ht,
          (paths i hi).2.2 t ht, and_self]
    change goal i (atTime P C (start i) (deadline i)).plant
    rw [(trace _ le_rfl).1]
    exact (paths i hi).2.1

/-- In the unrestricted case only physical paths and consistent labels matter. -/
theorem withMemory_iff [Nonempty A] (D : Set I) :
    P.WithMemory boot start deadline goal D ↔
      ∃ state send reg, P.Paths start deadline goal D state send ∧
        P.Labels boot deadline D state send reg := by
  obtain ⟨a⟩ := ‹Nonempty A›
  simpa [WithMemory, Under] using P.under_iff boot start deadline goal (fun _ _ _ => True)
    (fun m _ => ⟨(a, m), trivial⟩) D

/-- Exact responses possible with this register. Boot and deadlines are
parameters of the deployment, independent of which response is requested. -/
def memoryMenu (read : (i : I) → S → V i) : Set ((i : I) → V i) :=
  Set.range fun code : Table M O A => fun i =>
    read i (P.result code (boot i) (start i) (deadline i))

theorem fits_memoryMenu (read : (i : I) → S → V i) (x : (i : I) → V i) (D : Set I) :
    Fits (P.memoryMenu boot start deadline read) x D ↔
      P.WithMemory boot start deadline (fun i s => read i s = x i) D := by
  constructor
  · rintro ⟨_, ⟨code, rfl⟩, ok⟩
    exact ⟨code, ok⟩
  · rintro ⟨code, ok⟩
    exact ⟨_, ⟨code, rfl⟩, ok⟩

open Filter

/-- If no table works, some finite set of cases already refutes every
table. Take a limit of tables that solve each finite set. Every particular
physical run consults only finitely many entries of the limiting table. -/
theorem under_obstruction [Finite M] [Finite A] {D : Set I}
    (bad : ¬ P.Under boot start deadline goal rule D) :
    ∃ U : Finset I, ↑U ⊆ D ∧ ¬ P.Under boot start deadline goal rule ↑U := by
  classical
  by_contra! possible
  have partialFit (U : Finset I) := possible (U.filter (· ∈ D))
    (fun i hi => (Finset.mem_filter.mp hi).2)
  unfold Under at partialFit
  choose tables obey good using partialFit
  let F := Ultrafilter.of (atTop : Filter (Finset I))
  have vote (m : M) (o : O) : ∃ v, ∀ᶠ U in F, tables U m o = v :=
    Ultrafilter.eventually_exists_iff.mp
      (Eventually.of_forall fun U => ⟨tables U m o, rfl⟩)
  choose code agree using vote
  have trace (t : ℕ) (m : M) (s : S) :
      ∀ᶠ U in F, (Plan.unroll (tables U) t m).run P s = (Plan.unroll code t m).run P s := by
    induction t generalizing m s with
    | zero => exact Eventually.of_forall fun _ => rfl
    | succ t ih =>
      let reply := code m (P.sense s)
      refine ((agree m (P.sense s)).and (ih reply.2 (P.advance s reply.1))).mono ?_
      rintro U ⟨first, rest⟩
      simp only [Plan.unroll, Plan.run, first]
      exact rest
  have law (m : M) (o : O) : rule m o (code m o) := by
    obtain ⟨U, eq⟩ := (agree m o).exists
    exact eq ▸ obey U m o
  apply bad
  refine ⟨code, law, fun i hi => ?_⟩
  have cover : ∀ᶠ U in F, ({i} : Finset I) ⊆ U :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨U, mem, eq⟩ := (cover.and (trace (deadline i) (boot i) (start i))).exists
  have ok := good U i (Finset.mem_filter.mpr ⟨mem (Finset.mem_singleton_self _), hi⟩)
  rw [result, ← Plan.run_unroll] at ok ⊢
  exact eq ▸ ok

theorem memory_obstruction [Finite M] [Finite A] {D : Set I}
    (bad : ¬ P.WithMemory boot start deadline goal D) :
    ∃ U : Finset I, ↑U ⊆ D ∧ ¬ P.WithMemory boot start deadline goal ↑U := by
  have free (T : Set I) : P.Under boot start deadline goal (fun _ _ _ => True) T ↔
      P.WithMemory boot start deadline goal T := by simp [Under, WithMemory]
  obtain ⟨U, sub, fail⟩ := P.under_obstruction boot start deadline goal _ (mt (free D).mp bad)
  exact ⟨U, sub, mt (free ↑U).mpr fail⟩

theorem memoryMenu_finiteCharacter [Finite M] [Finite A] (read : (i : I) → S → V i) :
    FiniteCharacter (P.memoryMenu boot start deadline read) := by
  intro x D bad
  rw [fits_memoryMenu] at bad
  obtain ⟨U, sub, fail⟩ := P.memory_obstruction boot start deadline _ bad
  exact ⟨U, sub, by rwa [fits_memoryMenu]⟩

end Plant
end Rati.Physics.Embedded
