import Rati.Market.Laws

/-! Run with `lake env lean examples/Experiment.lean` after building the library.

Somebody claims that it makes no difference whether a die is thrown with the left hand, the right
hand, or a cup. In each round a coin picks one of the three, and the cup twice as often. Somebody
else sees only the number that came up, and bets on what the coin had picked. -/

open Rati.Market.Monitor Rati.Market.Referee

namespace ExperimentExamples

/-- One round: what was staked on the left hand, the right hand and the cup, and the pick. -/
def bet (stake : Vector Nat 3) (pick : Fin 3) : Round 3 := ⟨#v[1, 1, 2], stake, pick⟩

def play (rounds : List (Round 3)) : Score := rounds.foldl see Score.one

/-- The first round after which the claim is wrong. -/
def wrongAt (bits : Nat) (rounds : List (Round 3)) : Option Nat :=
  (List.range (rounds.length + 1)).find? fun t => wrong bits (play (rounds.take t))

-- Stakes like the coin win nothing and lose nothing.
#guard wrongAt 1 ((List.range 100).map fun t => bet #v[1, 1, 2] ⟨t % 3, by omega⟩) = none

-- Somebody always knows if it was the left hand. Then they win the factor 4. Otherwise they stake like
-- the coin among the other two, and win the factor 4/3 by what they can rule out. Without rounding, 10
-- rounds would do. The referee rounds in favour of the claim, which costs up to 2 bits.
def knows (pick : Fin 3) : Round 3 := bet (if pick = 0 then #v[1, 0, 0] else #v[0, 1, 2]) pick
#guard wrongAt 10 ((List.range 100).map fun t => knows ⟨t % 3, by omega⟩) = some 12

-- Somebody who only boasts loses all of their money when they are wrong once, and it stays lost.
#guard wrongAt 1 (bet #v[1, 0, 0] 1 :: (List.range 100).map fun _ => knows 0) = none

-- What a law costs: "these six settings give the same" may be refuted with 10 bits in 4 rounds, and
-- "these two quantities do not act together" in 25 at best (`one_equation`).
#guard (List.range 100).find? (fun t => 2 ^ 10 ≤ 6 ^ t) = some 4
#guard (List.range 100).find? (fun t => 2 ^ 10 * 3 ^ t ≤ 4 ^ t) = some 25

open Rati.Market.Experiment

/-- info: 'Rati.Market.Experiment.blind_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blind_test

/-- info: 'Rati.Market.Experiment.wrong_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms wrong_le

/-- info: 'Rati.Market.Experiment.price_of_a_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms price_of_a_law

/-- info: 'Rati.Market.Experiment.one_constant_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_constant_iff

end ExperimentExamples
