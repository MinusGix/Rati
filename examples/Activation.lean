import Rati.Bridge.Activation

/-!
# The same signal frequencies can call for opposite triggers

Two equally likely blocks. Each of two visible signals occurs once,
yielding 2 before a first-use setup charge of 3. They either appear in
the same block or in separate blocks. The table uses expected weights.
-/

namespace ActivationExamples

open Finset Rati.Bridge.Activation

def together (b : Bool) : Finset Bool := if b then univ else ∅
def apart (b : Bool) : Finset Bool := {b}
def gain (_ : Bool) : ℚ := 1
def fee (_ : Bool) : ℚ := 3 / 2

theorem same_marginals (s : Bool) :
    (active together {s}).card = 1 ∧ (active apart {s}).card = 1 ∧
    net together gain fee {s} = -1 / 2 ∧ net apart gain fee {s} = -1 / 2 := by
  cases s <;> decide +kernel

/-- Accepting either signal alone loses, accepting both wins. Split the
single expected setup charge equally to certify optimality. -/
theorem joint_optimum :
    net together gain fee univ = 1 / 2 ∧
    ∀ T, net together gain fee T ≤ net together gain fee univ := by
  refine ⟨by decide +kernel, check_sound _ _ _ _ (fun b _ => if b then 3 / 4 else 0) ?_⟩
  decide +kernel

/-- Identical singleton margins, but now it is optimal never to fire. -/
theorem separate_optimum :
    net apart gain fee univ = -1 ∧
    ∀ T, net apart gain fee T ≤ net apart gain fee ∅ := by
  refine ⟨by decide +kernel, check_sound _ _ _ _ (fun b s => if b = s then 1 else 0) ?_⟩
  decide +kernel

end ActivationExamples
