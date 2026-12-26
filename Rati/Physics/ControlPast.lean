/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMemory

/-!
# Which continuations preserve an actual past?

The code is constant throughout each deployment. Compare tables with the
same initial register that give exactly the actual past plant states,
registers and raw commands in every case. This pins exactly the entries
already used. The interface can also protect arbitrary further entries.

At the current tick the remaining command choices form an explicit product.
At later deadlines the same rows can be queried again in a new order. The
path criterion and finite obstruction theorem still apply.
-/

@[expose] public section

namespace Rati.Physics.Embedded

open ControlFactors

variable {I M O S A : Type} {V : I → Type}

/-- Compare installations changing only the code table. -/
def Circuit.usingTable (C : Circuit M O A) (code : Table M O A) : Circuit M O A :=
  ⟨C.initial, code⟩

namespace Plant

variable (P : Plant S O A) (C : Circuit M O A) (start : I → S) (now : I → ℕ)

/-- Preserve the trajectory up to and including the current register and plant.
The current command has not yet been sent. -/
def SamePast (code : Table M O A) : Prop :=
  (∀ i, ∀ t ≤ now i,
    (atTime P (C.usingTable code) (start i) t).plant = (atTime P C (start i) t).plant ∧
    (atTime P (C.usingTable code) (start i) t).memory = (atTime P C (start i) t).memory) ∧
  ∀ i, ∀ t < now i, output P (C.usingTable code) (start i) t = output P C (start i) t

/-- An entry used in any one of the recorded executions. -/
def used : Set (M × O) :=
  {r | ∃ i, ∃ t < now i, localState P C (start i) t = r}

theorem memory_next (s : S) (t : ℕ) : (atTime P C s (t + 1)).memory =
    (C.tick (localState P C s t).1 (localState P C s t).2).2 := by
  simp only [atTime_succ, step, code_fixed, localState]

/-- Past outputs and register writes pin whole rows of the table. No
unexecuted entry is needed to explain the given observations of the past. -/
theorem samePast_iff (code : Table M O A) :
    P.SamePast C start now code ↔
      ∀ m o, (m, o) ∈ P.used C start now → code m o = C.tick m o := by
  let D := C.usingTable code
  constructor
  · rintro ⟨same, sent⟩ m o ⟨i, t, ht, eq⟩
    have row : localState P D (start i) t = (m, o) := by
      rw [← eq, localState, localState, (same i t ht.le).1, (same i t ht.le).2]
    have out := sent i t ht
    have write := (same i (t + 1) ht).2
    rw [output, output, row, eq] at out
    rw [memory_next, memory_next, row, eq] at write
    exact Prod.ext out write
  · intro locked
    have stepEq (i t) (ht : t < now i)
        (s : (atTime P D (start i) t).plant = (atTime P C (start i) t).plant)
        (r : (atTime P D (start i) t).memory = (atTime P C (start i) t).memory) :
        D.tick (localState P D (start i) t).1 (localState P D (start i) t).2 =
          C.tick (localState P C (start i) t).1 (localState P C (start i) t).2 := by
      rw [localState, s, r]
      exact locked _ _ ⟨i, t, ht, rfl⟩
    have same (i) (t : ℕ) (ht : t ≤ now i) :
        (atTime P D (start i) t).plant = (atTime P C (start i) t).plant ∧
        (atTime P D (start i) t).memory = (atTime P C (start i) t).memory := by
      induction t with
      | zero => exact ⟨rfl, rfl⟩
      | succ t ih =>
        obtain ⟨s, r⟩ := ih (by omega)
        have eq := stepEq i t ht s r
        rw [plant_next, plant_next, output, output, memory_next, memory_next, eq, s]
        exact ⟨rfl, rfl⟩
    exact ⟨same, fun i t ht => congrArg Prod.fst
      (stepEq i t ht (same i t ht.le).1 (same i t ht.le).2)⟩

variable (protectedRows : Set (M × O))

/-- The protected part of the source can include all rows. In that case
the only possible table is the original one. -/
def Variant (code : Table M O A) : Prop :=
  P.SamePast C start now code ∧ ∀ m o, (m, o) ∈ protectedRows → code m o = C.tick m o

def locked : Set (M × O) := P.used C start now ∪ protectedRows

theorem variant_iff (code : Table M O A) :
    P.Variant C start now protectedRows code ↔
      ∀ m o, (m, o) ∈ P.locked C start now protectedRows → code m o = C.tick m o := by
  rw [Variant, samePast_iff]
  exact ⟨fun ⟨past, fixed⟩ m o h => Or.elim h (past m o) (fixed m o),
    fun h => ⟨fun m o r => h m o (.inl r), fun m o r => h m o (.inr r)⟩⟩

theorem fixed_source (code : Table M O A) :
    P.Variant C start now Set.univ code ↔ code = C.tick := by
  rw [variant_iff]
  exact ⟨fun h => funext fun m => funext fun o => h m o (.inr trivial), by rintro rfl _ _ _; rfl⟩

/-- Record a result after a further case-dependent number of ticks. -/
def continuation (extra : I → ℕ) (read : (i : I) → S → V i) : Set ((i : I) → V i) :=
  {x | ∃ code, P.Variant C start now protectedRows code ∧ ∀ i,
    read i (atTime P (C.usingTable code) (start i) (now i + extra i)).plant = x i}

/-- In a computation from the current state, only agreement on the locked
rows remains of the past constraint. The register cannot be reinitialized. -/
theorem fits_continuation (extra : I → ℕ) (read : (i : I) → S → V i)
    (x : (i : I) → V i) (D : Set I) :
    Fits (P.continuation C start now protectedRows extra read) x D ↔
    P.Under (fun i => (atTime P C (start i) (now i)).memory)
      (fun i => (atTime P C (start i) (now i)).plant) extra (fun i s => read i s = x i)
      (fun m o v => (m, o) ∈ P.locked C start now protectedRows → v = C.tick m o) D := by
  have after (code) (valid : P.Variant C start now protectedRows code) (i : I) :
      P.result code (atTime P C (start i) (now i)).memory (atTime P C (start i) (now i)).plant
        (extra i) = (atTime P (C.usingTable code) (start i) (now i + extra i)).plant := by
    obtain ⟨s, m⟩ := valid.1.1 i (now i) le_rfl
    rw [← s, ← m]
    exact P.continue_result _ _ _ _
  constructor
  · rintro ⟨y, ⟨code, valid, eq⟩, ok⟩
    refine ⟨code, (P.variant_iff ..).mp valid, fun i hi => ?_⟩
    rw [after code valid i]
    exact (eq i).trans (ok i hi)
  · rintro ⟨code, rule, ok⟩
    have valid := (P.variant_iff ..).mpr rule
    refine ⟨_, ⟨code, valid, fun _ => rfl⟩, fun i hi => ?_⟩
    rw [← after code valid i]
    exact ok i hi

theorem continuation_finiteCharacter [Finite M] [Finite A]
    (extra : I → ℕ) (read : (i : I) → S → V i) :
    FiniteCharacter (P.continuation C start now protectedRows extra read) := by
  intro x D bad
  rw [fits_continuation] at bad
  obtain ⟨U, sub, fail⟩ := P.under_obstruction _ _ _ _ _ bad
  exact ⟨U, sub, by rwa [fits_continuation]⟩

end Plant
end Rati.Physics.Embedded
