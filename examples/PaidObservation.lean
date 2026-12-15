import Rati.Counterfactual.Parity

/-! Run with `lake env lean examples/PaidObservation.lean` after building the library. -/

open Rati.Physics Rati.Counterfactual.SharedPremise

namespace PaidObservation

-- Four questions about the left wire and one about the right.
def count (i : Fin 2) : ℕ := if i = 0 then 4 else 1
def price (i : Fin 2) : ℕ := if i = 0 then 1 else 2

def late := keep 3 (fun i => count i * price i)
def early := keep 3 (fun i => (∑ j, count j) * price i)

def costs (S : Finset (Fin 2)) :=
  (lateCost 3 late.card count price (cache late) (fetch late) S,
   earlyCost 3 early.card count price (cache early) (recover early) S)

#eval (late, early, costs {0})
#guard late = {0}
#guard early = {0, 1}
#guard ∀ S, costs S = (5, 6)

-- Now one bit is available. Of three wires, only 0 or 1 can become expensive.
def targets : Finset (Fin 3) := {0, 1}

def trial (S : Finset (Fin 3)) (expensive query : Fin 3) :=
  let t := answer targets false (parityOn targets S) expensive query
  ((repaired (Fin 3)).conduct S t, (repaired (Fin 3)).spent (spike expensive) S t)

#eval (trial {0, 2} 0 0, trial {0, 2} 1 1, trial {0, 2} 1 2)
#guard ∀ S, ∀ i ∈ targets, ∀ q,
  trial S i q = (decide (q ∈ S), 1)

-- An outside bit spoils the price guarantee even if it is mixed into parity.
example (read : Bool → Fin 3 → Experiment.Test (Fin 3) Bool Bool) :
    ¬ Handles targets (parityOn Finset.univ) read 1 := by
  intro h
  rw [← show targets.card - 1 = 1 by decide] at h
  have bad := spike_unique (by decide) h {2}
  revert bad
  decide

end PaidObservation
