import Rati.LogicalInduction.Proposer

/-! Two independently valued claims. The firm buys two shares of the first
claim each day. The proposal underprices it on day zero and thereafter uses
yesterday's published price. Run with `lake env lean examples/Proposer.lean`. -/

open Rati.LogicalInduction Rati.LogicalInduction.Proposer

namespace ProposerExamples

def worlds : WorldStream (Bool × Bool) := .const Set.univ

def payout (w : Bool × Bool) (φ : Bool) : ℚ :=
  if (if φ then w.1 else w.2) then 1 else 0

def table := finiteTable worlds payout (dec := fun _ _ => isTrue (Set.mem_univ _))

theorem unit01 : ∀ w ∈ worlds.atDay 0, ∀ φ, 0 ≤ payout w φ ∧ payout w φ ≤ 1 := by
  intro w _ φ
  unfold payout
  split_ifs <;> norm_num

def buyers (_ : ℕ) : ExprStrategy Bool ℚ where
  day _ := ⟨[(true, .const 2)]⟩
  causal n := Nat.zero_le n

def model (n : ℕ) (hist : Market Bool ℚ) (φ : Bool) : ℚ :=
  if φ then
    if n = 0 then 1/4 else hist (n-1) φ + 1/2
  else 2/3

def published := market table unit01 buyers model

-- At 1/4, the firm's maximum profit 3/4 exceeds today's limit of 1/2.
#guard firmProfit table buyers (fun _ _ => 0) 0 (model 0 (fun _ _ => 0))
    (payout (true, false)) = 3/4
#guard !passes table buyers (fun _ _ => 0) 0 (model 0 (fun _ _ => 0))
#guard passes table buyers (fun _ _ => 0) 0 (published 0)

-- Only the traded quote is repaired. Day one sees the corrected 1/2.
#guard published 0 true = 1/2
#guard published 0 false = 2/3
#guard published 1 true = 1
#guard published 1 false = 2/3
#eval (List.range 3).map fun n => (published n true, published n false)

-- The full enumeration of core witnesses also runs on this finite model.
#guard market table unit01 coreEnum model 0 true = 1/4

end ProposerExamples
