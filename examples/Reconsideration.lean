import Rati.Physics.Reconsideration

/-! Run with `lake env lean examples/Reconsideration.lean` after `lake build Rati.Physics`. -/

open Rati.Physics.Embedded Rati.Physics.SelfLocation Rati.Physics.Reliability
open Rati.Physics.Reconsideration

-- Correct reports pay four. A second pulse after the echo pays 5/2.
-- Here the first command and the echo agree, then the two devices diverge.
def receipt (P : Policy) (c : Channel) :=
  let out := output (plant c) (circuit P) (.ready false 4 true)
  (out 0, (localState (plant c) (circuit P) (.ready false 4 true) 1).2,
    out 1, collected 4 (5 / 2) P c false true)

def committed := commit 4 (5 / 2) (37 / 50)
def replanning := anticipate 4 (5 / 2) (37 / 50)

#eval receipt committed .clean
#eval receipt replanning .clean
#guard receipt committed .clean = (.probe, .echo true, .report true, 4)
#guard receipt replanning .clean = (.probe, .echo true, .probe, 5 / 2)
#guard receipt committed .inverted = (.probe, .echo false, .report false, 0)
#guard receipt replanning .inverted = (.probe, .echo false, .probe, 5 / 2)

-- Expected payments under the same profile. The worst case for the report
-- differs from record to record, while one profile governs the whole policy.
def payments (p : ℚ) :=
  let v : Profile := fun _ _ => leastFavorable p
  (p, reconsider 4 (5 / 2) p, value 4 (5 / 2) (commit 4 (5 / 2) p) v,
    value 4 (5 / 2) (anticipate 4 (5 / 2) p) v)

#eval ([5 / 8, 37 / 50, 3 / 4, 4 / 5, 17 / 20, 1] : List ℚ).map payments
#guard payments (5 / 8) = (5 / 8, .abstain, 5 / 2, 5 / 2)
#guard payments (37 / 50) = (37 / 50, .abstain, 74 / 25, 5 / 2)
#guard payments (4 / 5) = (4 / 5, .abstain, 16 / 5, 5 / 2)
#guard payments (17 / 20) = (17 / 20, .follow, 17 / 5, 17 / 5)

-- On a smaller offer, anticipating the future abstention changes the first move.
#guard reconsider 4 1 (37 / 50) = .abstain
#guard (anticipate 4 1 (37 / 50)).start false = .report false
#guard (commit 4 1 (37 / 50)).start false = .probe

-- The whole open interval of strict loss, including the change in formula at 3/4.
example (p : ℚ) (hp : p ≤ 1) :
    replanValue 4 (5 / 2) p < max (max 2 (5 / 2)) (p * (4 : Prize).val) ↔
      5 / 8 < p ∧ p < 17 / 20 := by
  rw [loss_iff]
  norm_num [lower, max_def]
  split
  · constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · rw [← one_div, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
