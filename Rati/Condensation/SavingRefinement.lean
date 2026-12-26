/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SilenceCriterion

/-!
# Saving over silence is monotone under arbitrary refinements
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E F X Y : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
  {x : Bool → E → X} {y : Bool → F → Y} {p : F → E}

private theorem first (μ : Law E) (x : Bool → E → X) :
    info μ x = μ.H (x false) - μ.given (x false) (x true) := by
  rw [info,joint_reports,given]
  unfold reports
  ring

theorem info_of_refinement (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) : info μ x ≤ info ν y := by
  let z := fun i => x i ∘ p
  rw [← info_pull push,first,first]
  change ν.H (z false) - ν.given (z false) (z true) ≤ _
  have a := ν.given_le (z false) (reads true)
  have b := ν.given_le (y true) (reads false)
  linarith only [a,b,ν.given_swap (z false) (y true),ν.given_swap (y false) (y true)]

/-- Total saving relative to a constant shared record. -/
def savingOverSilence (μ : Law E) (x : Bool → E → X) := info μ x - μ.bestExcess x

theorem saving_nonneg (μ : Law E) (x : Bool → E → X) :
    0 ≤ savingOverSilence μ x := sub_nonneg.mpr (best_le_info μ x)

private theorem saved {S : Type} (μ : Law E) (x : Bool → E → X) (s : E → S) :
    info μ x - objective μ x s =
      min (min (info μ x - μ.given s (x false)) (info μ x - μ.given s (x true)))
        (μ.H s - μ.given s (x false) - μ.given s (x true)) := by
  have diff (v a b : ℝ) : v - max a b = min (v-a) (v-b) := by
    rcases le_total a b with h|h
    · rw [max_eq_right h,min_eq_right (sub_le_sub_left h _)]
    rw [max_eq_left h,min_eq_left (sub_le_sub_left h _)]
  rw [objective,diff,diff]
  congr 1
  ring

/-- More informative observations can increase the cost. They can
only improve the saving over silence, even if mutual information
also increases. -/
theorem saving_of_refinement (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) :
    savingOverSilence μ x ≤ savingOverSilence ν y := by
  rw [savingOverSilence,savingOverSilence,← push.bestExcess x,← info_pull push]
  let z := fun i => x i ∘ p
  obtain ⟨D,_,ρ,g,S,s,_,a,_,eq⟩ := minimum ν z
  have c := best_le (x := y) a (raw_decodes (fun i => y i ∘ g) s)
  refine le_trans ?_ (sub_le_sub_left c _)
  rw [← eq,raw_worst,raw_worst,← info_pull a z,← info_pull a y,saved,saved]
  have r (i) : Function.FactorsThrough (z i ∘ g) (y i ∘ g) := fun _ _ e => reads i e
  have b := info_of_refinement push reads
  rw [← info_pull push,← info_pull a z,← info_pull a y] at b
  have l := ρ.given_le s (r false)
  have t := ρ.given_le s (r true)
  exact min_le_min (min_le_min (sub_le_sub b l) (sub_le_sub b t))
    (sub_le_sub (sub_le_sub_left l _) t)

end Rati.Condensation.TwoReader
