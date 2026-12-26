/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryTies
import Rati.Condensation.ParitySymmetricValue

/-!
# The common binary formula with neither reader first

At any noise there is exactly one probability at which sending the
two flags makes all three information quantities equal. Compare the
cost of that record with the agreement gate.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority Priority.Diagonal TwoReader

namespace Binary

variable {n : Noise} {μ : Law Bool} {i : Report}

theorem both_budgets (n : Noise) (μ : Law Bool) (i : Report) (j : Bool) :
    (law n μ μ).given (announce i .both) (obs j) = side n.p (μ.p i.2) := by
  have k := pull_costs (law n μ μ).push_id (s := announce i .both)
    (b := false) (m := .both) (i := i) (fun _ _ => Iff.rfl)
  cases j
  · exact k.2.1.trans (both_cost _ _)
  exact k.2.2

theorem both_info (n : Noise) (μ : Law Bool) (i : Report) (j : Bool) :
    gained (law n μ μ) obs (announce i .both) j - info (law n μ μ) obs =
      imbalance n (μ.p i.2) := by
  have h := (message_costs n μ i .both).1
  rw [gained,both_budgets,h,info_eq,imbalance,joint]
  linarith only [both_cost n.p (μ.p i.2)]

theorem both_iff (n : Noise) (μ : Law Bool) (i : Report) (j : Bool) :
    gained (law n μ μ) obs (announce i .both) j = info (law n μ μ) obs ↔
      μ.p i.2 = Diagonal.balanced n := by
  have u : μ.p i.2 ∈ Icc (0 : ℝ) 1 := ⟨μ.p.nonneg _,(unit μ.p _).2⟩
  rw [← sub_eq_zero,both_info]
  exact (balance_sign n u).2.1

/-- For these symmetric messages saturation of the three information
bounds is exactly the condition for attaining the common optimum
on or above the crossing. There is no further budget hypothesis. -/
theorem both_optimal (high : crossing.p ≤ n.p) (μ : Law Bool) (i : Report) (j : Bool) :
    worst (law n μ μ) obs (raw obs (announce i .both)) = commonValue Bool n.p ↔
      gained (law n μ μ) obs (announce i .both) j = info (law n μ μ) obs := by
  rw [raw_worst,binary_value_all,both_iff,balance_eq n high]
  have h := (message_costs n μ i .both).1
  rw [objective,info_eq,both_budgets,both_budgets,max_self,h]
  have e : log 2 - binEntropy n.p + side n.p (μ.p i.2) + side n.p (μ.p i.2) -
      (Priority.entropy n.p (μ.p i.2) (μ.p i.2) + extra n.p (μ.p i.2) .both) =
        joint n.p (μ.p i.2) (μ.p i.2) := by
    rw [joint]
    linarith only [both_cost n.p (μ.p i.2)]
  have u : μ.p i.2 ∈ Icc (0 : ℝ) 1 := ⟨μ.p.nonneg _,(unit μ.p _).2⟩
  rw [e,← cost_eq n u]
  exact Diagonal.optimal_iff n high u

end Binary

/-- No entropy cutoff on the root. Solve for equal information
first, then take the cheaper of that record and a gate. -/
theorem binary_symmetric_value (n : Noise) :
    commonValue Bool n.p = min (binEntropy n.p / 2) (side n.p (Diagonal.balanced n)) :=
  (binary_value_all n).trans (balance_cost n)

/-- An equivalent formulation entirely in terms of the actual records. -/
theorem binary_symmetric (n : Noise) (μ : Law Bool) (i : Binary.Report)
    (eq : gained (law n μ μ) obs (Binary.announce i .both) false = info (law n μ μ) obs) :
    let ρ := law n μ μ
    let s := Binary.announce i .both
    (∀ j, gained ρ obs s j = info ρ obs) ∧
      worst ρ obs (raw obs s) = ρ.given s (obs false) ∧
      commonValue Bool n.p = min (binEntropy n.p / 2) (ρ.given s (obs false)) := by
  have u := (Binary.both_iff n μ i false).mp eq
  have a (j) := (Binary.both_iff n μ i j).mpr u
  obtain ⟨l,r⟩ := (tied_iff (law n μ μ) obs (Binary.announce i .both)).mpr ⟨a false,a true⟩
  dsimp only
  exact ⟨a,by rw [raw_worst,objective,← r,← l,max_self,max_self],
    by rw [binary_symmetric_value,Binary.both_budgets,u]⟩

end Rati.Condensation.NoisyParity.Masks
