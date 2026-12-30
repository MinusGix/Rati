import Rati.Bridge.AcquisitionValidation

/-!
# Selecting between two predictors of a helper's value

Each group has two independent fair bits. Buying yields +2 on a hit (the
first bit) and −2 on a miss, passing yields zero. Candidate true reads the
hit bit, candidate false reads the independent proxy. Either costs 1/4.
-/

namespace AcquisitionValidationExamples

open Rati.Learning Rati.Math Rati.Bridge.DemandSignal Rati.Bridge.AcquisitionValidation
open Rati.LogicalInduction.EpisodicInfraRL (empMean)

abbrev Group := Bool × Bool

def fair : ProbDist Group ℚ := .uniform

def utility (x : Group) (buy : Bool) : ℚ := if buy then (if x.1 then 2 else -2) else 0

def readBit (c : Bool) (x : Group) := if c then x.1 else x.2

def cap (c : Bool) : ℚ := if c then 1 else 2

theorem moments (c a : Bool) : variance fair (contrast utility id (readBit c) a) = cap c := by
  simp only [variance, fair, ProbDist.expect, Fintype.sum_prod_type, Fintype.sum_bool]
  cases c <;> cases a <;> norm_num [contrast, utility, readBit, cap]

theorem values :
    blind fair utility = 0 ∧
    payoff fair utility id (readBit true) = 1 ∧
    payoff fair utility id (readBit false) = 0 := by
  norm_num [blind, finMax_bool, payoff, fair, ProbDist.expect, Fintype.sum_prod_type,
    Fintype.sum_bool, utility, readBit]

def certificate {n : ℕ} (c : Bool) (xs : Fin n → Group) :=
  lower (paired utility id readBit) (fun _ _ => 0) (fun _ => 1 / 2) c xs

/-- Even if validation chooses the candidate, the probability of paying
for the proxy is at most 98/2145, less than five percent. -/
theorem proxy_risk (pick : (Fin 256 → Group) → Bool) :
    probability (panel fair 256) (fun xs =>
      1 / 4 ≤ certificate (pick xs) xs ∧ pick xs = false) ≤ 98 / 2145 := by
  have h := iid_false_purchase fair utility id readBit fair (n := 256) (by decide)
    (fun _ _ => 0) (fun _ => 1 / 2) cap (by simp)
    (fun c a => (moments c a).le) (by norm_num) pick (fun _ => 1 / 4)
  refine le_trans ?_ (h.trans ?_)
  · apply probability_mono
    rintro xs ⟨passed, wrong⟩
    refine ⟨passed, ?_⟩
    rw [wrong, values.2.2, values.1]
    norm_num
  · norm_num [Fintype.sum_bool, cap]

/-- A possible held-out panel that fools the test. -/
def aligned : Fin (128 + 128) → Group :=
  Fin.append (fun _ : Fin 128 => (true, true)) (fun _ : Fin 128 => (false, false))

theorem possible : 0 < panel fair 256 aligned := by
  change 0 < ∏ i : Fin 256, fair (aligned i)
  apply Finset.prod_pos
  intro i _
  norm_num [fair]

theorem both_pass (c : Bool) : certificate c aligned = 1 / 2 := by
  have h (a : Bool) : paired utility id readBit c a aligned = 1 := by
    unfold paired empMean
    rw [Fin.sum_univ_add]
    simp only [aligned, Fin.append_left, Fin.append_right]
    cases c <;> cases a <;> norm_num [contrast, utility, readBit]
  norm_num [certificate, lower, finMin_bool, h]

end AcquisitionValidationExamples
