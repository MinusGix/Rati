/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Physics.MemoryLoss
import Rati.Physics.DecisionMemory

/-!
# Does the branch updater induce a coarsest representation?

The decoder sees the original reply at the queried echo. This makes
some pairs of rows distinguishable without using the stored message.
-/

namespace Rati.Physics.BranchMemory

open SelfLocation Reconsideration

def visible : Experiment Bool Row Reply := ⟨fun y r => r y⟩
def required (rule : Rule) : Experiment Bool Row Reply :=
  ⟨fun y r => rule (r y) (r (!y))⟩

def exactTask (rule : Rule) := DecisionTask.predict visible (required rule)

theorem exact_iff {M : Type} (rule : Rule) (store : Row → M) :
    (exactTask rule).Works store ↔ ∃ read, Exact rule store read := by
  constructor
  · rintro ⟨read, h⟩
    exact ⟨read, fun r y => h y r⟩
  · rintro ⟨read, h⟩
    exact ⟨read, fun y r => h r y⟩

/-- Admitting a conditional loss changes the accepted answer sets, while
leaving the observation and all reserve constraints unchanged. -/
def relaxedTask (d : Prize) (s p k ε : ℚ) : DecisionTask Bool Row Reply Reply where
  see := visible
  accepts y r a :=
    permits d s k (r y) (r (!y)) a = true ∧
    localValue d s p (revise d s p k (r y) (r (!y))) ≤ localValue d s p a + ε

theorem within_iff {M : Type} (d : Prize) (s p k ε : ℚ) (store : Row → M) :
    (relaxedTask d s p k ε).Works store ↔ ∃ read, Within d s p k store read ε := by
  constructor
  · rintro ⟨read, h⟩
    exact ⟨read, fun r y => h y r⟩
  · rintro ⟨read, h⟩
    exact ⟨read, fun y r => h r y⟩

private theorem third (a b : Reply) : ∃ c : Reply, c ≠ a ∧ c ≠ b := by
  cases a <;> cases b <;> first
    | exact ⟨.follow, by decide⟩
    | exact ⟨.reverse, by decide⟩
    | exact ⟨.abstain, by decide⟩

/-- If any unseen branch can change the answer, there is no coarsest
partition of whole rows. A third row differs from each of the two conflicting
rows at both echoes and can therefore share a message with either one. -/
theorem coarsest_iff_ignores_other (rule : Rule) :
    (∃ (B : Type) (store : Row → B), (exactTask rule).Coarsest store) ↔
      ∀ a b c, rule a b = rule a c := by
  let _ : Nonempty Reply := ⟨.follow⟩
  unfold exactTask
  rw [DecisionTask.coarsest_predict_iff]
  simp only [DecisionTask.predict_compatible, visible, required]
  constructor
  · intro trans a b c
    obtain ⟨u, hu, _⟩ := third a a
    obtain ⟨v, hv, hv'⟩ := third b c
    let row := fun (i j : Reply) (y : Bool) => if y then j else i
    apply trans (x := row a b) (y := row u v) (z := row a c) _ _ false rfl
    · intro y
      cases y <;> simp [row, Ne.symm hu, Ne.symm hv]
    · intro y
      cases y <;> simp [row, hu, hv']
  · intro h x _ z _ _ y he
    rw [he]
    exact h _ _ _

/-- A sharp message bound above one state rules out a coarsest partition. -/
theorem Classes.no_coarsest {rule : Rule} {n : ℕ} (C : Classes rule n) (hn : 1 < n)
    {B : Type} (store : Row → B) : ¬ (exactTask rule).Coarsest store := by
  intro h
  have eq := (coarsest_iff_ignores_other rule).mp ⟨B, store, h⟩
  have he : (⟨0, by omega⟩ : Fin n) = ⟨1, hn⟩ := C.separates (eq C.witness _ _)
  exact Nat.zero_ne_one (congrArg Fin.val he)

end Rati.Physics.BranchMemory
