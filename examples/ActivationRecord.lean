import Rati.Bridge.ActivationRecord

/-!
# Identical singleton and pair prices, opposite purchase decisions

There are three signals and four equally weighted blocks. Each signal
contributes gross 7. Each activated block costs 6. Even masks consist of
the empty set and three pairs. Odd masks consist of three singletons and
the full set. Every signal occurs twice and every pair occurs once in
either population.
-/

namespace ActivationRecordExamples

open Finset Rati.Bridge.Activation Rati.Bridge.ActivationRecord

abbrev Signal := Fin 3
abbrev Block := Option Signal

def evenMask : Block → Finset Signal
  | none => ∅
  | some s => univ.erase s

def oddMask : Block → Finset Signal
  | none => univ
  | some s => {s}

def price (mask : Block → Finset Signal) := net mask (fun _ => 7) (fun _ => 6)

/-- Exhaust the eight possible trigger sets. -/
theorem prices : ∀ T : Finset Signal, (price evenMask T, price oddMask T) =
    if T = ∅ then (0, 0) else if T = univ then (3, -3) else
      if T.card = 1 then (-5, -5) else (-4, -4) := by
  decide +kernel

theorem agree (T : Finset Signal) (h : T.card ≤ 2) : price evenMask T = price oddMask T := by
  have proper : T ≠ univ := by rintro rfl; simp at h
  have e := prices T
  rw [ite_eq_right proper] at e
  split_ifs at e <;> exact (Prod.mk.inj e).1.trans (Prod.mk.inj e).2.symm

theorem full_prices : price evenMask univ = 3 ∧ price oddMask univ = -3 := by
  have live : (univ : Finset Signal) ≠ ∅ := univ_nonempty.ne_empty
  simpa [live] using prices univ

theorem opposite_optima (T : Finset Signal) :
    (T ≠ univ → price evenMask T < price evenMask univ) ∧
    (T ≠ ∅ → price oddMask T < price oddMask ∅) := by
  have e := prices T
  rw [full_prices.1, show price oddMask ∅ = 0 from net_empty _ _ _]
  split_ifs at e <;> obtain ⟨a, b⟩ := Prod.mk.inj e <;> rw [a, b] <;> norm_num <;> grind

/-- The entry indexed by all three signals records the missing distinction. -/
theorem recovered : recover (price evenMask) univ = 0 ∧ recover (price oddMask) univ = -6 := by
  unfold price
  rw [recover_net, recover_net]
  decide +kernel

end ActivationRecordExamples
