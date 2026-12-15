import Rati.Physics.BranchConcepts
import Rati.Counterfactual.SharedPremise

/-! Run with `lake env lean examples/DecisionMemory.lean` after building both libraries. -/

open Rati.Physics Rati.Counterfactual.SharedPremise

-- The earlier one-bit rule has a minimum message size, but no partition of
-- rows that merges every pair which could share a message.
example {B : Type} (encode : BranchMemory.Row → B) :
    ¬ (BranchMemory.exactTask (BranchMemory.revise 4 (5 / 2) (1 / 2) (5 / 2))).Coarsest encode :=
  BranchMemory.abstentionExample.no_coarsest (by decide) encode

-- The common root is missing. Try one surviving conclusion, then restore the root.
def report (S : Finset Bool) (i : Bool) :=
  ((network Bool).support.run (some i) (damaged S), (repaired Bool).run i S)

#eval report {false} false
#eval report {false} true
#guard report {false} false = (false, true)
#guard report {false} true = (false, false)

-- At decoding time the presence of the first conclusion is visible.
-- Either the second bit or the parity of the two bits is an optimal message.
def seen (i : Bool) := i = false
instance : DecidablePred seen := fun i => inferInstanceAs (Decidable (i = false))

def raw (S : Finset Bool) := decide (true ∈ S)
def parity (S : Finset Bool) := raw S != decide (false ∈ S)

private theorem inspect_code (f : Bool → Bool → Bool)
    (cancel : ∀ a b c, f a c = f b c → a = b) :
    (inspect seen).Works (fun S => f (raw S) (decide (false ∈ S))) := by
  rw [inspect_works_iff]
  intro S T he
  have hv : false ∈ S ↔ false ∈ T := by
    simpa using congrArg (fun U => (⟨false, rfl⟩ : {i // seen i}) ∈ U) (congrArg Prod.snd he)
  have hm := congrArg Prod.fst he
  dsimp only at hm
  rw [decide_eq_decide.mpr hv] at hm
  have ht := cancel _ _ _ hm
  ext i
  cases i
  · exact hv
  · simpa [raw] using ht

example : (inspect seen).Works raw :=
  inspect_code (fun a _ => a) (by decide)

example : (inspect seen).Works parity :=
  inspect_code (fun a b => a != b) (by decide)

example {M : Type} [Fintype M] {f : Finset Bool → M} (h : (inspect seen).Works f) :
    2 ≤ Fintype.card M := by
  have count : Fintype.card {i // ¬ seen i} = 1 := by decide
  simpa [count] using inspect_lower seen h

def messages (S : Finset Bool) :=
  (decide (false ∈ S), raw S, parity S)

#eval ([∅, {false}, {true}, {false, true}] : List (Finset Bool)).map messages
#guard raw ∅ = raw {false}
#guard parity {false} = parity {true}
#guard raw ∅ ≠ raw {true}
#guard parity ∅ ≠ parity {true}

example {M : Type} (f : Finset Bool → M) : ¬ (inspect seen).Coarsest f :=
  inspect_no_coarsest seen (a := false) (b := true) rfl (by decide) f

-- With three conclusions, one missing, request any surviving conclusion.
-- Every pair of contexts has a common answer. All three together have none.
def options (missing : Fin 3) :=
  ([0, 1, 2] : List (Fin 3)).filter fun a =>
    (repaired (Fin 3)).run a (Finset.univ.erase missing)

#eval ([0, 1, 2] : List (Fin 3)).map options
#guard options 0 = [1, 2]
#guard options 1 = [0, 2]
#guard options 2 = [0, 1]

example (i j : Fin 3) : (chooseSurvivor (Fin 3)).Compatible i j :=
  pair_survives (by simp) i j

example : ¬ (chooseSurvivor (Fin 3)).Works (fun _ => ()) := no_constant ()
example : (chooseSurvivor (Fin 3)).Works (fun i => decide (i = 0)) :=
  bit_suffices (b := 1) (by decide)
