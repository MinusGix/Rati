/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Physics.ControlMarkGap
import Rati.Physics.ControlRecorderCheck

/-!
# When keeping an intervention record is indispensable

Check the state-aware and blind capacity tests on the pair writer.
A counter on the naturals illustrates why the existence of a finest
resettable description requires a hypothesis.
-/

namespace Rati.Physics.MarkExamples

open EditAction PairWriter

def three := edits (Fin 3)

def alphabet : List (Fin 3) := [0, 1, 2]

#guard Fintype.card (State (Fin 3)) == 21
#guard (three.strongest alphabet).card == 3
#guard three.allCovered alphabet
#guard three.markedSize alphabet == 27
#guard three.slots alphabet == 2
#guard !three.checkBlind alphabet Bool
#guard (edits Bool).checkBlind [false, true] Bool

/-- With three letters, remembering the ambiguity bit alone suffices
only if it can be updated with access to the physical state. -/
theorem gap : three.WithStorage Bool ∧ ¬ three.BlindStorage Bool ∧
    three.BlindStorage (Fin 3) := by
  refine ⟨one_bit, ?_, (blind_iff _).mpr ⟨Function.Embedding.refl _⟩⟩
  rw [three, blind_iff, Function.Embedding.nonempty_iff_card_le]
  decide

theorem impossible : ¬ ∃ (V : Type) (read : State (Fin 3) → V), three.Captures read := by
  rw [three.captures_iff, three.separated_iff alphabet (by decide)]
  have small := three.storage_iff alphabet (by decide) Unit
  simpa only [Fintype.card_unit] using mt small.mpr (needs_bit (I := Fin 3))

/-- Every physical state is reachable. The duplication comes entirely
from tracking which strongest guarantee has been established. -/
theorem extra : Function.Surjective (Marked.state (E := three)) ∧
    ¬ Function.Injective (Marked.state (E := three)) := by
  rw [marked_surjective_iff, marked_injective_iff, ← three.captures_iff]
  exact ⟨covered, impossible⟩

namespace InfiniteCounter

def counter : EditAction ℕ Unit := ⟨fun n _ => n + 1⟩

theorem count (w : List Unit) (x : ℕ) :
    counter.execute w x = x + w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change counter.execute w (x + 1) = _
    rw [ih, List.length_cons]
    omega

theorem capped (n : ℕ) : counter.Resettable (fun k => min k n) := by
  refine ⟨fun x y h _ => ?_, List.replicate n (), fun x y => ?_⟩
  · change min (x + 1) n = min (y + 1) n
    omega
  · rw [count, count, List.length_replicate]
    omega

/-- Every finite cap is resettable. A readout determining them all
would have to remember arbitrarily large counter values. -/
theorem no_finest {V : Type} (read : ℕ → V) (h : counter.Resettable read) :
    ∃ n : ℕ, ¬ Function.FactorsThrough (fun k => min k n) read := by
  obtain ⟨w, ok⟩ := h.reset
  refine ⟨w.length + 1, fun factor => ?_⟩
  have eq : min (counter.execute w 0) (w.length + 1) =
      min (counter.execute w 1) (w.length + 1) := factor (ok 0 1)
  rw [count, count] at eq
  omega

theorem quotient_fails : ¬ counter.Resettable counter.code := by
  intro h
  obtain ⟨n, fail⟩ := no_finest _ h
  obtain ⟨f, eq, _⟩ := (capped n).factors
  exact fail (fun _ _ same =>
    (congrFun eq _).symm.trans ((congrArg f same).trans (congrFun eq _)))

end InfiniteCounter
end Rati.Physics.MarkExamples
