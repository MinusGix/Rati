import Rati.Bridge.LemmaReuse

/-!
# A loss worth remembering

Two candidate records give exactly the same decision on each known batch.
On a mixture of the batches, charging for a failed search separates them.
All work counts, including the baseline attempt and the unsuccessful use.
-/

namespace LemmaReuseExamples

open Rati.Bridge.LemmaReuse Rati.Learning

/-- The lemma either unlocks a new proof or fails to help. On a miss the
slower candidate consumes nine extra units of work, the quicker one just one. -/
def replay (slow hit : Bool) (_ : Unit) : Pair :=
  ⟨⟨false, 4⟩, ⟨hit, if hit then 4 else if slow then 13 else 5⟩, 1⟩

def profile (slow hit : Bool) : Ledger := batch (replay slow hit)

def forget (_ : Bool) := ()

/-- Even varying every price cannot distinguish the records when a pure
continuation is announced. On misses, always pass. -/
theorem pure_decisions (hit : Bool) (prize fee : ℚ) (hf : 0 ≤ fee) :
    Decides (fun slow => (profile slow hit).gross prize fee) forget := by
  intro setup hs
  cases hit with
  | false =>
    refine ⟨fun _ => false, fun slow => ?_⟩
    cases slow <;>
      norm_num [Optimal, profile, batch, replay, Ledger.gross] <;> linarith
  | true =>
    refine ⟨fun _ => decide (setup ≤ prize - fee), fun slow => ?_⟩
    norm_num [Optimal, profile, batch, replay, Ledger.gross]
    intro h
    linarith

def fair : ProbDist Bool ℚ := ⟨fun _ => 1 / 2, by intros; norm_num, by norm_num⟩

-- Each proof is worth 12. Retrieving the lemma costs 1. Setting it up costs 2.
def net (slow hit : Bool) := (profile slow hit).net 12 1 2

#guard net false true = 9
#guard net true true = 9
#guard net false false = -4
#guard net true false = -12
#guard fair.expect (net false) = 5/2
#guard fair.expect (net true) = -3/2
#guard announced fair (net false) = 9/2
#guard announced fair (net true) = 9/2
#eval [false, true].map fun slow =>
  (fair.expect (net slow), hidden fair (net slow), announced fair (net slow))

/-- The same stored bit would need to recommend both buying and passing. -/
theorem mixture_forces_distinction : ¬ Sufficient profile forget := by
  intro h
  obtain ⟨buy, ok⟩ := h Bool fair id 12 1 (by norm_num) (by norm_num) 2 (by norm_num)
  have fast := ok false
  have slow := ok true
  cases hb : buy ()
  · norm_num [Optimal, forget, hb, fair, ProbDist.expect, profile, batch, replay,
      Ledger.gross] at fast
  · norm_num [Optimal, forget, hb, fair, ProbDist.expect, profile, batch, replay,
      Ledger.gross] at slow

/-- One newly checked goal can mask a lost baseline proof. -/
def swap (g : Bool) : Pair := ⟨⟨g, 4⟩, ⟨!g, 1⟩, 1⟩

#guard (batch swap).extra = 0
#guard (batch swap).net 12 1 2 = 2
#guard weighted swap (fun g => if g then 12 else 0) 1 2 = -10

end LemmaReuseExamples
