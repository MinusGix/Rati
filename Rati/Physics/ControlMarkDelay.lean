/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkProduct
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Max

/-!
# Changing the deadline without a wait command

A minimum-image writer permutes its own image. By returning to the
initial minimum image and repeating the trip, a blind controller can
arrange a delay that is neutral on every remaining possible state.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} {E : EditAction X A}

def repeatWord (u : List A) : ℕ → List A
  | 0 => []
  | n + 1 => u ++ repeatWord u n

theorem repeat_length (u : List A) (n : ℕ) :
    (repeatWord u n).length = n * u.length := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

private theorem repeat_add (u : List A) (m n : ℕ) :
    repeatWord u (m + n) = repeatWord u m ++ repeatWord u n := by
  induction m with
  | zero => simp [repeatWord]
  | succ m ih => rw [Nat.succ_add, repeatWord, ih, repeatWord, List.append_assoc]

variable [Finite X]

/-- After any word one further word restores the *individual* starting
point for every member of this minimum image, uniformly. -/
theorem Mark.undo (b : E.Mark) (t : List A) :
    ∃ r, ∀ x ∈ b.val, E.execute r (E.execute t x) = x := by
  obtain ⟨v, hit⟩ := b.property.realized
  let u := t ++ v
  have maps (n : ℕ) (x) (hx : x ∈ b.val) : E.execute (repeatWord u n) x ∈ b.val := by
    induction n generalizing x with
    | zero => exact hx
    | succ n ih =>
      rw [repeatWord, execute_append]
      apply ih
      rw [← hit, show u = t ++ v from rfl, execute_append]
      exact ⟨_, rfl⟩
  obtain ⟨i, j, lt, same⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => E.execute (repeatWord u n)) (fun _ => Set.mem_univ _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt lt).ne'
  refine ⟨v ++ repeatWord u k, fun x hx => ?_⟩
  rw [← execute_append, ← List.append_assoc]
  change E.execute (repeatWord u k.succ) x = x
  rw [← hk]
  apply (b.property.transport (repeatWord u i)).injOn (maps _ x hx) hx
  rw [← E.execute_append, ← repeat_add, Nat.sub_add_cancel lt.le, ← same]

/-- A common delay which acts as the identity on this mark and is long
enough to write any mark. Even the case of an empty alphabet is allowed. -/
theorem Mark.delay (b : E.Mark) :
    ∃ pad, (∀ x ∈ b.val, E.execute pad x = x) ∧
      ∀ c : E.Mark, ∃ u, u.length ≤ pad.length ∧ E.image u = c.val := by
  classical
  choose word hit using fun c : E.Mark => c.property.realized
  let _ := Fintype.ofFinite E.Mark
  obtain ⟨c, _, mx⟩ := Finset.exists_max_image Finset.univ (fun c => (word c).length)
    ⟨b, Finset.mem_univ b⟩
  obtain ⟨r, fixed⟩ := b.undo (word c)
  refine ⟨word c ++ r, fun x hx => ?_, fun d => ⟨word d, ?_, hit d⟩⟩
  · rw [execute_append, fixed x hx]
  · exact (mx d (Finset.mem_univ _)).trans (by simp)

/-- Pick a delay before any proposed word. It preserves the input and
makes all minimum images attainable from the same mark at that deadline. -/
theorem Mark.deadline (b : E.Mark) :
    ∃ pad, (∀ x ∈ b.val, E.execute pad x = x) ∧
      ∀ t : List A, ∀ c : E.Mark, ∃ w : List A, w.length = (pad ++ t).length ∧
        E.execute w '' b.val = c.val := by
  obtain ⟨pad, fixed, bound⟩ := b.delay
  refine ⟨pad, fixed, fun t c => ?_⟩
  obtain ⟨u, le, hit⟩ := bound c
  let p := (pad ++ t).take ((pad ++ t).length - u.length)
  refine ⟨p ++ u, ?_, ?_⟩
  · simp only [p, List.length_append, List.length_take]
    omega
  · obtain ⟨z, eq⟩ := b.property.realized
    rw [← eq, ← image_append, ← List.append_assoc, c.property.after hit]

end Rati.Physics.EditAction
