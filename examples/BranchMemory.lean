import Rati.Physics.MemoryLoss

/-! Run with `lake env lean examples/BranchMemory.lean` after `lake build Rati.Physics`. -/

open Rati.Physics.Reconsideration Rati.Physics.BranchMemory

-- A three-unit prize, one-unit offer, 7/8 overall clean mass and a 1/2 fault price.
-- The conditional guarantees for reverse, abstain and follow are 0, 1 and 2.
theorem setting : ThreeWay 3 1 (7 / 8) (1 / 2) := by
  constructor <;> norm_num [lower]

def codec : Classes (revise 3 1 (7 / 8) (1 / 2)) 3 :=
  lowPrice _ _ _ _ setting.positive setting.below setting.prefers
    setting.price setting.small setting.gap

-- Store once, then answer either echo. The old reply for that echo is available.
def row (other : Reply) : Row := fun y => if y then other else .reverse

def compareMemory (other : Reply) :=
  let r := row other
  let cheap := cheapAbstention 3 1 (7 / 8)
  let m := codec.store r
  (other, m.val, codec.read m false (r false), readBit cheap (bit cheap r) false (r false))

#eval ([.follow, .abstain, .reverse] : List Reply).map compareMemory
#guard compareMemory .follow = (.follow, 2, .reverse, .reverse)
#guard compareMemory .abstain = (.abstain, 0, .abstain, .reverse)
#guard compareMemory .reverse = (.reverse, 1, .follow, .follow)

-- A single message for one row must have at least three states.
example (put : Row → Bool) (get : Bool → Bool → Reply → Reply) :
    ¬ Exact (revise 3 1 (7 / 8) (1 / 2)) put get := by
  intro h
  have := codec.minimal h
  simp at this

-- Before the baseline is known even eight states fall short.
example (put : (Bool → Row) → Fin 8) (get : Fin 8 → Bool → Bool → Reply → Reply) :
    ¬ ExactTable (revise 3 1 (7 / 8) (1 / 2)) put get := by
  intro h
  have := codec.minimal_table h
  simp at this

-- Check the best achievable worst-case losses, across all rows and both echoes.
example : Within 3 1 (7 / 8) (1 / 2) codec.store codec.read 0 :=
  exact_zero _ _ _ _ codec.exact_row

example : Within 3 1 (7 / 8) (1 / 2) (bit true) (readBit true) 1 := by
  have h := binary_upper _ _ _ _ setting
  norm_num [cheapAbstention, lower] at h
  exact h

example {ε : ℚ} {put : Row → Bool} {get : Bool → Bool → Reply → Reply}
    (h : Within 3 1 (7 / 8) (1 / 2) put get ε) : 1 ≤ ε := by
  have bound := binary_lower _ _ _ _ setting (by simp : Fintype.card Bool ≤ 2) h
  norm_num [lower] at bound
  exact bound

example {ε : ℚ} {put : Row → Unit} {get : Unit → Bool → Reply → Reply}
    (h : Within 3 1 (7 / 8) (1 / 2) put get ε) : 2 ≤ ε := by
  have bound := no_message_lower _ _ _ _ setting h
  norm_num [lower] at bound
  exact bound

-- The earlier 50% experiment needs just one bit. Same visible reply
-- and same echo, different messages and different optimal revisions.
def earlier (other : Reply) :=
  let r : Row := fun y => if y then other else .follow
  let m := abstentionExample.store r
  (m.val, abstentionExample.read m false (r false))

#eval earlier .follow
#eval earlier .abstain
#guard earlier .follow = (0, .abstain)
#guard earlier .abstain = (1, .follow)

-- The same local ranking can need fewer states as the fault price rises.
def pairCodec : Classes (revise 3 1 (7 / 8) 1) 2 :=
  middlePrice _ _ _ _ setting.positive setting.below setting.prefers
    (by norm_num) (by norm_num) (Or.inl le_rfl)

def constantCodec : Classes (revise 3 1 (7 / 8) 3) 1 :=
  highPrice _ _ _ _ setting.positive setting.below setting.prefers (by norm_num)

#guard pairCodec.store (row .reverse) = pairCodec.store (row .abstain)
#guard pairCodec.store (row .follow) ≠ pairCodec.store (row .abstain)
#guard constantCodec.store (row .follow) = constantCodec.store (row .reverse)
