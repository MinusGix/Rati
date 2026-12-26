/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlDriver
public import Rati.Physics.ControlRelease

/-!
# Comparing the physical handover and the first memoryless response

The two instants differ precisely by a trailing sequence of edits that
all act like the ordinary dynamics. For observations preserved by local
edits, both conventions give the same implementable laws, with the very
same driver and register.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {K A X Y Q : Type} (E : EditAction X A) (step : X → X)

def Silent (w : List A) : Prop := ∀ a ∈ w, ∀ x, E.move x a = step x

namespace Driver.Emits

variable {D : Driver K A} {k : K} {w : List A} (h : D.Emits k w)
include h

/-- At every time the actual machine still emits the remaining suffix. -/
theorem remaining (x : X) (t : ℕ) :
    D.Emits (history (D.system E step).step (k, x) t).1 (w.drop t) := by
  induction t generalizing k x w with
  | zero => exact h
  | succ t ih =>
    rw [history, Function.iterate_succ_apply]
    cases h with
    | halt stop =>
      simp only [system, stop, List.drop_nil]
      have tail := ih (.halt stop) (step x)
      rw [List.drop_nil] at tail
      exact tail
    | send go run =>
      rw [List.drop_succ_cons]
      simp only [system, go]
      exact ih run _

theorem rest_iff [Nonempty X] : (D.system E step).Rest k ↔ E.Silent step w := by
  let F := D.system E step
  obtain ⟨x⟩ := ‹Nonempty X›
  suffices ((F.Rest k → E.Silent step w ∧ F.row k = step) ∧
      (E.Silent step w → F.Rest k ∧ F.row k = step)) from
    ⟨fun rest => (this.1 rest).1, fun silent => (this.2 silent).1⟩
  induction h with
  | @halt k stop =>
    have rest : F.Rest k := by
      intro z
      have eq : F.update k z = k := by
        simp [F, ClosedSystem.update, ClosedSystem.signal, system, stop]
      rw [eq]
    have eq : F.row k = step := by
      funext z
      simp [F, ClosedSystem.row, ClosedSystem.act, system, stop]
    exact ⟨fun _ => ⟨by simp [Silent], eq⟩, fun _ => ⟨rest, eq⟩⟩
  | @send k j a w go run ih =>
    have next (y) : F.update k y = j := by
      simp [F, ClosedSystem.update, ClosedSystem.signal, system, go]
    have now (y) : F.row k y = E.move y a := by
      simp [F, ClosedSystem.row, ClosedSystem.act, system, go]
    constructor
    · intro rest
      have tail := rest.update x
      rw [next] at tail
      obtain ⟨silent, last⟩ := ih.1 tail
      have first : F.row k = step := by
        have same : F.row (F.update k x) = F.row k := (F.rest_iff k).mp rest [x]
        rw [next] at same
        exact same.symm.trans last
      refine ⟨fun b mem y => ?_, first⟩
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact (now y).symm.trans (congrFun first y)
      · exact silent _ inTail y
    · intro silent
      obtain ⟨tail, last⟩ := ih.2 (fun b mem => silent b (List.mem_cons_of_mem _ mem))
      have first : F.row k = step :=
        funext fun y => (now y).trans (silent a List.mem_cons_self y)
      refine ⟨(F.rest_iff k).mpr ?_, first⟩
      rintro (_ | ⟨y, v⟩)
      · rfl
      · change F.row (F.after (F.update k y) v) = _
        rw [next, (F.rest_iff _).mp tail, last, first]

/-- The time observed from the closed system is the first time all
remaining edits could be replaced by the normal dynamics. -/
theorem release_iff (x : X) (t : ℕ) :
    (D.system E step).Release k x t ↔
      E.Silent step (w.drop t) ∧ ∀ u < t, ¬ E.Silent step (w.drop u) := by
  let _ : Nonempty X := ⟨x⟩
  simp only [ClosedSystem.Release, (h.remaining E step x _).rest_iff E step]

theorem eventually (x : X) : ∃ t, (D.system E step).Release k x t := by
  classical
  have ok : ∃ t, E.Silent step (w.drop t) := ⟨w.length, by simp [Silent]⟩
  exact ⟨_, (h.release_iff E step x _).mpr ⟨Nat.find_spec ok, fun _ => Nat.find_min ok⟩⟩

theorem on_time (different : ∀ a, ¬ ∀ x, E.move x a = step x) (x : X) :
    (D.system E step).Release k x w.length := by
  rw [h.release_iff E step]
  refine ⟨by simp [Silent], fun u short silent => ?_⟩
  have live : w.drop u ≠ [] := by
    intro eq
    have len := congrArg List.length eq
    simp only [List.length_drop, List.length_nil] at len
    omega
  obtain ⟨a, mem⟩ := List.exists_mem_of_ne_nil _ live
  exact different a (silent a mem)

theorem delivers_iff (read : X → Y) (fixed : ∀ x a, read (E.move x a) = read x)
    (f : Y → Y) :
    (D.system E step).Delivers read k f ↔ E.Realizes step read f w := by
  by_cases diff : ∀ a, ¬ ∀ x, E.move x a = step x
  · refine ⟨fun ok x n => ?_, fun works x => ⟨_, h.on_time E step diff x, fun n => ?_⟩⟩
    · rw [← h.release E step]
      exact ok.at_release (h.on_time E step diff x) n
    · rw [h.release]
      exact works x n
  push Not at diff
  obtain ⟨a, same⟩ := diff
  let F := D.system E step
  have stable (x : X) (i : ℕ) : read (F.run i k x) = read x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have stay (z : K × X) : read (F.step z).2 = read z.2 := by
        simp only [F, system]
        split
        · exact fixed _ _
        · rw [← same]; exact fixed _ _
      rw [ClosedSystem.run, history_succ, stay]
      exact ih
  have eq (x : X) (t n : ℕ) :
      read (F.run (t + n) k x) = read (history step (E.execute w x) n) := by
    rw [← h.release E step]
    exact (stable x _).trans (stable x _).symm
  constructor
  · intro ok x n
    obtain ⟨t, _, law⟩ := ok x
    exact (eq x t n).symm.trans (law n)
  · intro works x
    obtain ⟨t, rel⟩ := h.eventually E step x
    exact ⟨t, rel, fun n => (eq x t n).trans (works x n)⟩

end Driver.Emits

/-- Testing the actual closed machine agrees with the driver synthesis
problem. Termination remains a requirement of this particular protocol. -/
theorem installed_iff_delivers (read : X → Y) (fixed : ∀ x a, read (E.move x a) = read x)
    (target : Q → Y → Y) (K : Type) :
    E.Installed step read target K ↔
      ∃ (D : Driver K A) (boot : Q → K), ∀ q,
        (∃ w, D.Emits (boot q) w) ∧ (D.system E step).Delivers read (boot q) (target q) := by
  constructor
  · rintro ⟨D, boot, run⟩
    refine ⟨D, boot, fun q => ?_⟩
    obtain ⟨w, emitted, works⟩ := run q
    refine ⟨⟨w, emitted⟩, (emitted.delivers_iff E step _ fixed _).mpr (fun x n => ?_)⟩
    rw [← emitted.release E step]
    exact works x n
  · rintro ⟨D, boot, run⟩
    refine ⟨D, boot, fun q => ?_⟩
    obtain ⟨⟨w, emitted⟩, works⟩ := run q
    exact ⟨w, emitted, fun x n => by
      rw [emitted.release]
      exact (emitted.delivers_iff E step _ fixed _).mp works x n⟩

end Rati.Physics.EditAction
