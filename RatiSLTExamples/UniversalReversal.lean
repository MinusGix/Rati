/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReversalTest
import RatiSLTExamples.AdaptiveAverages

/-! # A vanishing null weight for every positive critical scale -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {r c : ℝ} {R S : ℕ → ℝ}

/-- The policy sees the score and the budget. It needs neither the
latent weight S nor its scaled limit c. The slack can depend on c. -/
theorem common_rule (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (B : ℕ → ℝ) :
    let Y : (n : ℕ) → Fin n → Ω → Bool := fun _ i => Xs i
    let U := Local.universalRule D Y B
    Tendsto (Local.trimmedCap D B) atTop (𝓝 0) ∧
    (∀ n ω, U n ω ∈ Icc 0 (Local.trimmedCap D B n)) ∧
    ((∃ r, Local.ReversesAll P D Y B r) ↔
      ∀ a < Local.crossover 0, ∀ᶠ n in atTop, a ≤ Real.sqrt (scale D n) * B n) ∧
    (Local.SufficientBudget D B → Local.ReversesAll P D Y B U) := by
  intro Y U
  have hx := fair_sample hiid D
  exact ⟨Local.trimmedCap_zero ht B, fun n => (Local.universal_allowed (hx n) B).2,
    Local.universal_budget_iff hx hd ht, Local.universal_suffices hx hd ht⟩

/-- At the least universal scaled cap the cutoff is exactly the
harmonic mean of 1 + Z² for a standard Gaussian Z. -/
theorem harmonic_cutoff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => scale D n * S n) atTop (𝓝 c)) :
    let Y : (n : ℕ) → Fin n → Ω → Bool := fun _ i => Xs i
    let a := Local.crossover 0
    let U := fun n => Local.scoreRule D Y n a (a / Real.sqrt (scale D n))
    Local.adaptiveScale a = Local.effective 0 ∧
    Tendsto (fun n => ∫ ω, effect (U n ω) D Xs n (S n) ω ∂P) atTop (𝓝 (Local.gaussianEffect c)) ∧
    Tendsto (fun n => ModelEffect.change (∫ ω, baseCost (U n ω) D Xs n ω ∂P)
      (∫ ω, assessment (U n ω) D Xs n (S n) ω ∂P)) atTop (𝓝 (c / (2 * Local.effective 0 + c))) ∧
    Local.gaussianEffect c < c / (2 * Local.effective 0 + c) := by
  intro Y a U
  have ha : 0 ≤ a := (Local.crossover_pos le_rfl).le
  have hu := (fixed_cutoff hiid hd ht hs hc he ha).2
  have hj := hu.2
  have hl := (Local.universal_iff ha).mpr le_rfl _ hc
  have heq : Local.adaptiveScale a = Local.effective 0 := Local.crossover_scale le_rfl
  rw [Local.adaptiveEffect, heq] at hj hl
  exact ⟨heq, hu.1, hj, hl⟩


/-- At the least common cap, success at every positive scale,
agreement with the cutoff rule, and optimality at a single scale
are equivalent. The first equivalence does not depend on S. -/
theorem boundary_rule {B : ℕ → ℝ} {U : ℕ → Ω → ℝ}
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => scale D n * S n) atTop (𝓝 c))
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) (hm : ∀ n, Measurable (U n))
    (hr : ∀ᶠ n in atTop, Local.Allowed (B n) (U n))
    (hw : Tendsto (fun n => Real.sqrt (scale D n) * B n) atTop (𝓝 (Local.crossover 0))) :
    let Y : (n : ℕ) → Fin n → Ω → Bool := fun _ i => Xs i
    let R := fun n => Local.scoreRule D Y n (Local.crossover 0) (B n)
    (Local.ReversesAll P D Y B U ↔ Tendsto (fun n =>
      ∫ ω, Real.sqrt (scale D n) * |U n ω - R n ω| ∂P) atTop (𝓝 0)) ∧
    (Local.ReversesAll P D Y B U ↔
      Tendsto (fun n => ModelEffect.change (∫ ω, baseCost (U n ω) D Xs n ω ∂P)
        (∫ ω, assessment (U n ω) D Xs n (S n) ω ∂P)) atTop
          (𝓝 (c / (2 * Local.effective 0 + c)))) := by
  intro Y R
  have hx := fair_sample hiid D
  have h := Local.boundary_iff hx hd ht hb hm hr hw
  refine ⟨h.trans ?_, ?_⟩
  · unfold Local.AgreesWithScore
    simp_rw [← mul_sub, abs_mul, fun n => abs_of_pos (Local.root_pos (D n))]
    rfl
  have hh := Local.optimal_iff_agreement hx hd ht hb (Local.crossover_pos le_rfl).le
    hw hr hs hc he
  rw [Local.adaptiveEffect, Local.crossover_scale le_rfl] at hh
  exact h.trans hh.symm

end Rati.SLT.DiscountProbe.Atom
