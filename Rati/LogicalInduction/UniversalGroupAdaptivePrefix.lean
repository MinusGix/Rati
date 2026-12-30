/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveProgram

/-!
# Primitive recursive continuations of a finite reply history

Each finite linear question can be answered by a quote with at most
one nonzero coordinate. Thus every finite transcript can be reproduced
by a primitive recursive market with any prescribed primitive recursive
constant tail. No effectiveness of the original market is required.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

private theorem represent (p : ℕ → ℚ) (q : Portfolio ℕ ℚ) :
    ∃ r : ℕ → ℚ, Primrec r ∧ value r q = value p q := by
  rcases q.support.eq_empty_or_nonempty with empty | ⟨j, hj⟩
  · rw [Finsupp.support_eq_empty.mp empty]
    exact ⟨fun _ => 0, .const 0, by simp⟩
  let x := value p q / q j
  refine ⟨Pi.single j x, ?_, ?_⟩
  · have test : PrimrecPred (fun k : ℕ => k = j) := Primrec.eq.comp .id (.const _)
    refine (Primrec.ite test (.const x) (.const 0)).of_eq ?_
    intro k
    by_cases h : k = j
    · simp [h]
    simp [h]
  rw [value_single_left]
  exact mul_div_cancel₀ _ (Finsupp.mem_support_iff.mp hj)

private theorem eventually_fixed {n : ℕ} {P : Market ℕ ℚ} {p : ℕ → ℚ}
    (rows : ∀ i, Primrec (P i)) (fixed : ∀ i ≥ n, P i = p) : Primrec₂ P := by
  induction n generalizing P with
  | zero =>
    exact ((rows 0).comp Primrec.snd).of_eq fun x =>
      congrFun ((fixed 0 le_rfl).trans (fixed x.1 (Nat.zero_le _)).symm) _
  | succ n ih =>
    have tail : Primrec₂ fun i => P (i + 1) :=
      ih (fun i => rows (i + 1)) fun i hi => fixed _ (Nat.succ_le_succ hi)
    have step : Primrec₂ fun (x : ℕ × ℕ) i => P (i + 1) x.2 :=
      tail.comp Primrec.snd (Primrec.snd.comp .fst)
    refine (Primrec.nat_casesOn .fst ((rows 0).comp .snd) step).of_eq ?_
    rintro ⟨_ | _, j⟩ <;> rfl

/-- On the finite past use one-coordinate quotes with the same exact
answers. From the requested date onwards use the fixed row. -/
theorem primitive_continuation (ask : Code) (P : Market ℕ ℚ) (n : ℕ)
    {p : ℕ → ℚ} (comp : Primrec p) :
    ∃ X : Market ℕ ℚ, Primrec₂ X ∧
      history (transcript ask X) n = history (transcript ask P) n ∧ ∀ i ≥ n, X i = p := by
  let q i := shares (complete ask (encode (history (transcript ask P) i)))
  choose Y eff agree using fun i => represent (P i) (q i)
  let X : Market ℕ ℚ := fun i => if i < n then Y i else p
  have fixed (i) (hi : n ≤ i) : X i = p := ite_eq_right hi.not_gt
  have rows (i) : Primrec (X i) := by
    unfold X
    split
    · exact eff i
    exact comp
  refine ⟨X, eventually_fixed rows fixed, ?_, fixed⟩
  suffices ∀ k ≤ n, history (transcript ask X) k = history (transcript ask P) k from this n le_rfl
  intro k hk
  induction k with
  | zero => simp [history]
  | succ k ih =>
    have prev := ih (Nat.le_of_succ_le hk)
    have eq : X k = Y k := ite_eq_left hk
    rw [Inspection.history_succ, Inspection.history_succ, transcript_step,
      transcript_step, prev, eq]
    exact congrArg (fun a => history (transcript ask P) k ++ [a]) (agree k)

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
