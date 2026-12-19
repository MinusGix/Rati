/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlLimits

/-!
# Two failures at an unbounded deadline

A blind writer emits one bit per tick. Beyond the end of the finite word,
the tape reads either zero or the last bit. In the former case every binary
splice is possible but arbitrary simultaneous choices need not be. In the
latter case even the family of splicable cuts has no representing partition.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Tape

open ControlFactors

abbrev Store := ℕ × (ℕ → Bool)
def blank : Store := (0, fun _ => false)

def writer (repeatLast : Bool) : Plant Store Unit Bool where
  sense _ := ()
  advance s b := (s.1 + 1, fun i =>
    if i < s.1 then s.2 i else if i = s.1 ∨ repeatLast then b else false)

def possible (m : Bool) : Set (ℕ → Bool) :=
  (writer m).anytime (V := fun _ => Bool) (fun _ => blank) (fun i s => s.2 i)

private def after (m : Bool) (x : ℕ → Bool) (n : ℕ) : Store :=
  (n + 1, fun i => if i ≤ n then x i else if m then x n else false)

private def send (m b : Bool) : (writer m).Effect :=
  Plant.Effect.ofPlan (writer m) (.step (fun _ => b) (fun _ => .done))

private theorem build (m : Bool) (x : ℕ → Bool) (n : ℕ) :
    ∃ f : (writer m).Effect, f.act blank = after m x n := by
  induction n with
  | zero =>
    refine ⟨send m (x 0), Prod.ext rfl (funext fun i => ?_)⟩
    cases i <;> simp [send, Plant.Effect.ofPlan, Plan.run, writer, blank, after]
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    refine ⟨f * send m (x (n + 1)), ?_⟩
    rw [Plant.Effect.mul_act, hf]
    refine Prod.ext rfl ?_
    funext i
    rcases lt_trichotomy i (n + 1) with h | rfl | h
    · simp [send, Plant.Effect.ofPlan, Plan.run, writer, after, h, h.le, Nat.le_of_lt_succ h]
    · simp [send, Plant.Effect.ofPlan, Plan.run, writer, after]
    · simp [send, Plant.Effect.ofPlan, Plan.run, writer, after, h.not_ge, h.not_gt, h.ne']

theorem possible_iff (m : Bool) (x : ℕ → Bool) :
    x ∈ possible m ↔ ∃ n b, ∀ i ≥ n, x i = if m then b else false := by
  constructor
  · rintro ⟨f, rfl⟩
    let ok (s : Store) := ∃ n b, ∀ i ≥ n, s.2 i = if m then b else false
    have preserve {k : ℕ} (p : Plan Unit Bool k) (s : Store) (h : ok s) :
        ok (p.run (writer m) s) := by
      induction p generalizing s with
      | done => exact h
      | step send next ih =>
        apply ih
        refine ⟨s.1 + 1, send (), fun i hi => ?_⟩
        simp [writer, show ¬ i < s.1 by omega, show i ≠ s.1 by omega]
    obtain ⟨p, eq⟩ := f.fastest
    have done := preserve p blank ⟨0, false, fun _ _ => by simp [blank]⟩
    rw [eq] at done
    exact done
  · rintro ⟨n, b, stable⟩
    obtain ⟨f, eq⟩ := build m x n
    refine ⟨f, funext fun i => ?_⟩
    change (f.act blank).2 i = x i
    rw [eq]
    by_cases hi : i ≤ n
    · simp [after, hi]
    · simp [after, hi, stable i (by omega), stable n le_rfl]

/-- With zero padding, binary splicing always stays within finite support. -/
theorem all_cuts (B : Set ℕ) : Cut (possible false) B := by
  intro x hx y hy
  obtain ⟨m, _, left⟩ := (possible_iff ..).mp hx
  obtain ⟨n, _, right⟩ := (possible_iff ..).mp hy
  refine (possible_iff ..).mpr ⟨max m n, false, fun i hi => ?_⟩
  by_cases mem : i ∈ B
  · rw [splice_inside mem]; exact left i (max_le_iff.mp hi).1
  · rw [splice_outside mem]; exact right i (max_le_iff.mp hi).2

/-- Nevertheless the all-ones request cannot be assembled from the parts. -/
theorem no_assembly :
    ¬ ∀ x, x ∈ possible false ↔
      ∀ i, Fits (possible false) x {j | inseparable (possible false) i j} := by
  intro assemble
  have bad : (fun _ => true) ∈ possible false := by
    apply (assemble _).mpr
    intro i
    refine ⟨fun j => decide (j = i), (possible_iff ..).mpr
      ⟨i + 1, false, fun j hj => by simp [show j ≠ i by omega]⟩, fun j same => ?_⟩
    have : j = i := (same {i} (all_cuts _)).mp rfl
    simp [this]
  obtain ⟨n, _, eq⟩ := (possible_iff ..).mp bad
  exact (by decide : true ≠ false) (eq n le_rfl)

/-- With last-bit padding, each singleton can be edited independently. -/
theorem singleton_cut (j : ℕ) : Cut (possible true) {j} := by
  intro x _ y hy
  obtain ⟨n, b, stable⟩ := (possible_iff ..).mp hy
  refine (possible_iff ..).mpr ⟨max n (j + 1), b, fun i hi => ?_⟩
  rw [splice_outside (show i ∉ ({j} : Set ℕ) by simp; omega)]
  exact stable i (by omega)

/-- A splice on the even positions would have to alternate forever. -/
theorem even_failure : ¬ Cut (possible true) {i | i % 2 = 0} := by
  intro cut
  have constant (b : Bool) : (fun _ => b) ∈ possible true :=
    (possible_iff ..).mpr ⟨0, b, fun _ _ => rfl⟩
  obtain ⟨n, b, stable⟩ := (possible_iff ..).mp (cut _ (constant true) _ (constant false))
  have even := stable (2 * n) (by omega)
  have odd := stable (2 * n + 1) (by omega)
  rw [splice_inside (show 2 * n ∈ {i | i % 2 = 0} by simp)] at even
  rw [splice_outside (show 2 * n + 1 ∉ {i | i % 2 = 0} by simp)] at odd
  exact (by decide : true ≠ false) (even.trans odd.symm)

theorem no_partition :
    ¬ ∃ parts : Setoid ℕ, ∀ B, Cut (possible true) B ↔ ∀ i ∈ B, ∀ j, parts i j → j ∈ B := by
  rintro ⟨parts, cuts⟩
  apply even_failure
  apply (cuts _).mpr
  intro i hi j same
  have eq : j = i := (cuts {i}).mp (singleton_cut i) i rfl j same
  exact eq.symm ▸ hi

end Rati.Physics.Embedded.Tape
