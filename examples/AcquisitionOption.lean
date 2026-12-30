import Rati.Bridge.AcquisitionOption
import Rati.Bridge.Activation

/-!
# When to pay for a reusable proof plan

The fee is three in each block. All numbers are totals in the same
units of utility. Requests carry only a Boolean signal.
-/

namespace AcquisitionOptionExamples

open Rati.Bridge.AcquisitionOption Rati.Bridge.Activation

def lastUse : Forest Bool := .cons ⟨false, 2, 3⟩ .nil .nil

def twice : Forest Bool := .cons ⟨false, 2, 3⟩ lastUse .nil

/-- Each gain alone falls short. The first purchase earns one overall.
Lowering the first gain by one leaves a tie, resolved by skipping. -/
theorem continuation_matters :
    twice.Consistent ∧ lastUse.value.premium = 2 ∧
    (twice.best.1 false).1 = true ∧ twice.run twice.best false = 1 ∧
    twice.run twice.myopic false = 0 ∧
    ((Forest.cons ⟨false, 1, 3⟩ lastUse .nil).best.1 false).1 = false := by
  unfold twice lastUse
  simp only [Forest.Consistent]
  decide +kernel

/-- The first block has a strong request followed by a weak one.
The second block contains only the identical weak request. -/
def blocks : Forest Bool := .cons ⟨true, 4, 3⟩ lastUse lastUse

def gate (r : Request Bool) (paid : Bool) := r.signal || paid

theorem ownership_matters :
    blocks.Consistent ∧ blocks.run (blocks.rule gate) false = 3 ∧
    blocks.value.waiting = 3 ∧
    blocks.run (blocks.trigger (fun _ => true)) false = 2 := by
  unfold blocks lastUse
  simp only [Forest.Consistent]
  decide +kernel

/-- A trigger with no ownership bit is exactly the static shared-setup
problem on this incidence table. Even the best such trigger loses one. -/
theorem static_ceiling (fire : Bool → Bool) :
    let T := Finset.univ.filter (fun s => fire s)
    let seen (b : Bool) := if b then Finset.univ else ({false} : Finset Bool)
    blocks.run (blocks.trigger fire) false = net seen (fun _ => 4) (fun _ => 3) T ∧
    blocks.run (blocks.trigger fire) false < blocks.run (blocks.rule gate) false := by
  have table : fire = fun s => if s then fire true else fire false := by
    funext s
    cases s <;> rfl
  rw [table]
  cases fire true <;> cases fire false <;> decide +kernel

end AcquisitionOptionExamples
