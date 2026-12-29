import Rati.Bridge.StoppingAudit

/-!
An audit samples two of the five proposed stops. The last goal continues
regardless of the audit. Only rescues among the proposed stops matter.
-/

namespace StoppingAuditExamples

open Rati.Bridge.Stopping Rati.Bridge.Stopping.Audit Rati.Bridge.LemmaReuse

def go (i : Fin 6) : Bool := decide (i.val = 5)
def stops := proposed id go

def test (k : ℕ) (i : Fin 6) : Search :=
  ⟨⟨decide (i.val < k) || go i, 9⟩, ⟨false, 1⟩⟩

theorem feasible : 2 ≤ stops.card := by decide +kernel

/-- This particular clean sample misses a loss. -/
theorem clean_but_lost :
    ({2, 3} : Finset (Fin 6)) ∈ clean (test 1) stops 2 ∧
      ¬ Retains (play (test 1) id go) := by
  rw [retains_iff_no_hidden]
  decide +kernel

theorem one_loss : cleanFraction (test 1) stops 2 feasible = 3 / 5 := by
  rw [cleanFraction_single _ _ _ (by decide +kernel)]
  decide +kernel

theorem two_losses : cleanFraction (test 2) stops 2 feasible = 3 / 10 := by
  rw [cleanFraction_eq]
  decide +kernel

end StoppingAuditExamples
