/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AtomicPriors

/-! # Posterior mass on the exact answer

For countable priors, a learner can recover the exact answer even
when different possible answers are arbitrarily close. The actual
posterior assigns asymptotically all mass to the correct answer.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {π : Measure W} [IsProbabilityMeasure π]
    {g : W → ℝ}
variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : ∀ i, LawFamily W (A i)}
    {R : Rule A ℝ}
variable [MeasurableSingletonClass W]

theorem VanishingRisk.expected_report (h : VanishingRisk P π g) (hg : BoundedReport g)
    {w : W} (hw : 0 < π {w}) :
    Tendsto (fun i => ((P i).law w).expect ((P i).posterior π g)) atTop (𝓝 (g w)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (h.at_atom hg hw).sqrt
  rw [Real.sqrt_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [Real.dist_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  let p := (P i).law w
  let f := (P i).posterior π g
  have hv : 0 ≤ p.expect (fun a => (f a - p.expect f)^2) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (p.nonneg _) (sq_nonneg _)
  rw [ProbDist.centered_second, sub_self, zero_pow (by decide), add_zero] at hv
  rw [riskAt, ProbDist.centered_second]
  exact le_add_of_nonneg_left hv

/-- Posterior probability of the answer class containing w.
The prior is over the original parameter, allowing many parameters
to give the same answer. -/
def answerMass {D Y : Type*} [Fintype Y] (Q : LawFamily W Y) (π : Measure W)
    (F : W → D) (w : W) :=
  Q.posterior π ({v | F v = F w}.indicator fun _ => (1 : ℝ))

variable {D : Type*} {F : W → D}

omit [MeasurableSingletonClass W] in
private theorem class_cost (w : W) (hf : MeasurableSet {v | F v = F w}) :
    BoundedReport ({v | F v = F w}.indicator fun _ => (1 : ℝ)) := by
  refine ⟨measurable_const.indicator hf, 1, zero_le_one, fun x => ?_⟩
  simp only [Set.indicator]
  split <;> norm_num

/-- A general decision may have an arbitrary answer type. We
only need the individual answer classes to be measurable. -/
theorem expected_answerMass (hc : CountablePrior π) {w : W}
    (hw : 0 < π {w}) (hf : MeasurableSet {v | F v = F w})
    (hs : ∀ x y, 0 < π {x} → 0 < π {y} → F x ≠ F y →
      Tendsto (fun i => 1 - tvDist ((P i).law x) ((P i).law y)) atTop (𝓝 0)) :
    Tendsto (fun i => ((P i).law w).expect ((P i).answerMass π F w)) atTop (𝓝 1) := by
  have hg := class_cost w hf
  have he : VanishingRisk P π ({v | F v = F w}.indicator fun _ => (1 : ℝ)) := by
    refine (vanishingRisk_iff_atoms hc hg).mpr fun x y hx hy hn => hs x y hx hy ?_
    intro h
    apply hn
    by_cases hx' : F x = F w
    · rw [indicator_of_mem (show x ∈ {v | F v = F w} from hx'),
        indicator_of_mem (show y ∈ {v | F v = F w} from h.symm.trans hx')]
    rw [indicator_of_notMem (show x ∉ {v | F v = F w} from hx'),
      indicator_of_notMem (show y ∉ {v | F v = F w} from fun hy' => hx' (h.trans hy'))]
  simpa only [answerMass, Set.indicator_of_mem (show w ∈ {v | F v = F w} from rfl)]
    using he.expected_report hg hw

theorem VanishingRisk.answer_mass (h : VanishingRisk P π g)
    (hg : BoundedReport g) (hc : CountablePrior π) {w : W} (hw : 0 < π {w}) :
    Tendsto (fun i => ((P i).law w).expect ((P i).answerMass π g w)) atTop (𝓝 1) :=
  expected_answerMass hc hw (measurableSet_eq_fun hg.measurable measurable_const)
    (fun _ _ => h.separates_atoms hg)

end Rati.SLT.LawFamily
