import Rati.Bridge.PreferenceMemory

/-! Run with `lake build examples/TemporalCompression.lean`. -/

open Rati.Bridge.TemporalCompression

namespace TemporalCompressionExamples

-- A three-use allowance. Rows are past uses, columns are additional
-- uses before the question. True means taking one more strictly helps.
def helps (past extra : ℕ) : Bool :=
  let h := List.replicate past true
  let s := (List.replicate extra true).foldl (Satiation.step 3) (Satiation.counter 3 h)
  decide (0 < s.val)

def table := (List.range 4).map fun n => (List.range 4).map (helps n)

#eval table
#guard table = [[true, true, true, false], [true, true, false, false],
                [true, false, false, false], [false, false, false, false]]

example : ¬ ∃ store : List Bool → Fin 3, Exact (Satiation.now 3) store ∧ Updatable store :=
  fun h => absurd ((Satiation.fits 3 3).mp h) (by decide)

example : ∃ store : List Bool → Fin 4, Exact (Satiation.now 3) store ∧ Updatable store :=
  (Satiation.fits 3 4).mpr le_rfl

-- Both histories currently favor an audit. The same debit separates them.
#guard !Balance.balanced [true] && !Balance.balanced [true, true]
#guard Balance.balanced [true, false] && !Balance.balanced [true, true, false]

-- A toggle and a reset. Both of the following blocks leave the switch
-- off from its initial state, but their effects on an incoming on-state differ.
def run (s : Bool) (xs : List Bool) : Bool :=
  xs.foldl (fun b toggle => if toggle then !b else false) s

def switchRank : Ranking Bool Bool :=
  fun h a b => a = b ∨ b = run false h

theorem same_initial_state :
    state switchRank [false] = state switchRank [true, true] := by
  refine Subtype.ext ((profile_eq_iff switchRank [false] [true, true]).mpr fun z => ?_)
  funext a b
  simp [switchRank, run]

theorem different_blocks :
    block switchRank [false] ≠ block switchRank [true, true] := by
  intro eq
  have h := (block_eq_iff _ _ _).mp eq [true] []
  have test := congrFun (congrFun h true) false
  simp [switchRank, run] at test

end TemporalCompressionExamples
