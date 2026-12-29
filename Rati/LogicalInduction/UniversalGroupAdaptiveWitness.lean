/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveCompute

/-!
# Effective witnesses to failure on the moving path

The certificates give the entire reply history through the current
stage. They also identify a strictly increasing computable sequence
of dates and a silent claim receiving a nonzero quote on every one.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

variable {ask publish : Code} (ok : Prepared ask publish)

open Computable

private theorem take_history (y : ℕ → ℚ) {m n : ℕ} (le : m ≤ n) :
    (history y n).take m = history y m := by
  apply List.ext_getElem
  · simp [history, le]
  intro i _ _
  simp [history]

theorem history_computable :
    Computable fun i => history (transcript ask (market ok)) (i + 1) := by
  have code := (certificates_computable ok).comp (owner_computable ok)
  have all := updated_prim.to_comp.comp (fst.comp code) (snd.comp code)
  refine (Primrec.list_take.to_comp.comp Computable.succ all).of_eq fun i => ?_
  let k := owner ok i
  have full : history (transcript ask (market ok)) (stage ok (k + 1)).time =
      updated (certificates ok k).1 (certificates ok k).2 :=
    ((stage ok k).outcome ok (agrees ok (k + 1))).1
  rw [← full]
  exact take_history _ ((intervalIndex_le (ends ok) i k).mp le_rfl)

theorem transcript_computable : Computable (transcript ask (market ok)) := by
  refine ((Primrec.list_getD 0).to_comp.comp (history_computable ok) Computable.id).of_eq ?_
  intro i
  have lt : i < (history (transcript ask (market ok)) (i + 1)).length := by simp [history]
  rw [id_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  simp only [history, List.getElem_ofFn, Option.getD_some]

theorem output_computable {Q : Market ℕ ℚ}
    (quotes : Quotes publish (transcript ask (market ok)) Q) : Computable₂ Q := by
  have input := ((history_computable ok).comp (α := ℕ × ℕ) fst).pair (Computable.snd)
  have run := Code.eval_part.comp (Computable.const publish) (Computable.encode.comp input)
  change Computable fun z : ℕ × ℕ => Q z.1 z.2
  exact Computable.encode_iff.mp (run.of_eq fun z => Part.eq_some_iff.mpr (quotes z.1 z.2))

/-- Knowing the programs suffices to locate arbitrarily late failures
without an oracle deciding daily support membership. -/
theorem effective_mistakes :
    ∃ I J : ℕ → ℕ, Computable I ∧ Computable J ∧ StrictMono I ∧
      ∀ k, (∀ w ∈ worlds.atDay (I k), w (J k) = 0) ∧
        read publish (transcript ask (market ok)) (I k) (J k) ≠ 0 := by
  have x := fst.comp (certificates_computable ok)
  have y := snd.comp (certificates_computable ok)
  refine ⟨_, _, day_prim.to_comp.comp x y, retire_prim.to_comp.comp x y, ?_,
    fun k => (stage ok k).failure ok (agrees ok (k + 1))⟩
  exact fun _ _ lt => Nat.lt_of_succ_lt_succ (ends ok lt)

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
