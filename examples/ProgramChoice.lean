import Rati.Bridge.ProgramChoice
import Rati.Physics.Selection

/-! Run with `lake env lean examples/ProgramChoice.lean` after building the library. -/

open Rati.Bridge.ProgramChoice Rati.Physics

namespace ProgramChoiceExamples

-- The probe cooperated and the opponent cooperated too.
#eval s!"Common optimal fixed moves = {((problem install).options blind () .C .C).card}"
#guard (problem install).options blind () .C .C = ∅
#guard (problem install).against blind () .C .C .C = {.kind}
#guard (problem install).against blind () .C .C .D = {.fair}

-- Change the probe, leaving the deployment menu alone.
#guard (problem install).options blind () .D .C = {.D}
#guard (problem install).options blind () .D .D = {.C}

-- Change only the menu, returning to the uninformative probe.
abbrev full := problem (id : Program → Program)
#eval s!"Only PrudentBot works = {decide (full.options blind () .C .C = {.prudent})}"
#guard full.options blind () .C .C = {.prudent}
#guard full.failures blind = ∅

-- At the crossing of the two fixed programs, the most one would
-- pay for the additional reasoning is 1/6 of a payoff unit.
#guard net (1/3) (1/6) .cooperate = 3/4
#guard net (1/3) (1/6) .defect = 3/4
#guard net (1/3) (1/6) .prudent = 3/4
#guard net (1/3) (1/7) .prudent > 3/4

-- Same diagnostic for selection. A single founder of unknown type
-- gives the same passive headcount. The subsidy costs one unit.
def founder (responsive x : Bool) : ℕ := if x = responsive then 1 else 0

def count : Experiment Unit Bool ℕ :=
  ⟨fun _ w => Selection.aggregate (fun _ => ())
    ((Selection.culture Selection.growth).run false (founder w) 2) ()⟩

abbrev funding (t : ℕ) := DecisionTask.bestResponse count
  (fun _ w => Selection.net (founder w) t 1)

-- At one generation the responsive type breaks even. At two the
-- types disagree. Retaining the type suffices for both decisions.
#eval [1, 2].map fun t =>
  let choices := (funding t).options (fun _ => ()) () () 1
  s!"Common optimal subsidy decisions at horizon {t} = {choices.card}"
#guard (funding 1).options (fun _ => ()) () () 1 = {false}
#guard (funding 2).options (fun _ => ()) () () 1 = ∅
#guard (funding 2).options id true () 1 = {true}
#guard (funding 2).options id false () 1 = {false}

end ProgramChoiceExamples
