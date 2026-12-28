/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveReversal
import RatiSLTExamples.PriorRecovery

/-! # Reversing the two risk summaries by selecting the null prior odds -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {r c : ℝ} {R S : ℕ → ℝ}
variable {a : ℝ}

def quarterCap (D : Design) (n : ℕ) := (Real.sqrt (Local.root (D n)))⁻¹

theorem quarterCap_limits (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (quarterCap D) atTop (𝓝 0) ∧
      Tendsto (fun n => Local.root (D n) * quarterCap D n) atTop atTop := by
  have hl := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (Local.time_top (n := id) ht))
  refine ⟨hl.inv_tendsto_atTop, hl.congr fun n => ?_⟩
  change Real.sqrt (Local.root (D n)) = Local.root (D n) * (Real.sqrt (Local.root (D n)))⁻¹
  rw [← div_eq_mul_inv, eq_div_iff (Real.sqrt_pos.mpr (Local.root_pos _)).ne',
    Real.mul_self_sqrt (Local.root_pos _).le]

theorem budget_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => scale D n * S n) atTop (𝓝 c)) :
    ∃! a, (0 < a ∧ Local.adaptiveEffect c a = Local.gaussianEffect c) ∧
      ∀ B : ℕ → ℝ, Local.CanReverse P D (fun _ i => Xs i) B S ↔
        ∃ b > a, ∀ᶠ n in atTop, b ≤ Real.sqrt (scale D n) * B n := by
  obtain ⟨a, ha, heq⟩ := Local.exists_crossover hc
  exact ⟨a, ⟨ha, fun _ => Local.reversal_iff (fair_sample hiid D) hd ht hs hc he ha.1 ha.2⟩,
    fun _ h => heq _ h.1⟩

/-- A fixed threshold on squared score, with odds zero or a/√t.
Both risks are evaluated on the same record with the same null weight. -/
theorem fixed_cutoff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => scale D n * S n) atTop (𝓝 c)) (ha : 0 ≤ a) :
    let Y : (n : ℕ) → Fin n → Ω → Bool := fun _ i => Xs i
    let R := fun n => Local.scoreRule D Y n a (a / Real.sqrt (scale D n))
    (∀ n ω, R n ω ∈ Icc 0 (a / Real.sqrt (scale D n))) ∧
      Tendsto (fun n => ∫ ω, effect (R n ω) D Xs n (S n) ω ∂P) atTop (𝓝 (Local.gaussianEffect c)) ∧
      Tendsto (fun n => ModelEffect.change (∫ ω, baseCost (R n ω) D Xs n ω ∂P)
        (∫ ω, assessment (R n ω) D Xs n (S n) ω ∂P)) atTop (𝓝 (Local.adaptiveEffect c a)) := by
  intro Y R
  have hb (n) : 0 ≤ a / Real.sqrt (scale D n) := div_nonneg ha (Local.root_pos _).le
  have hr (n) : Local.Allowed (a / Real.sqrt (scale D n)) (R n) :=
    Local.score_allowed (D := D) (Y := Y) (n := n) (fair_sample hiid D n) a (hb n)
  refine ⟨fun n => (hr n).2, Local.policyAverage_limit (fair_sample hiid D) hd ht hs hc he
    (fun n => (hr n).1) (Eventually.of_forall fun n ω => ((hr n).2 ω).1), ?_⟩
  have hw : Tendsto (fun n => Local.root (D n) * (a / Real.sqrt (scale D n))) atTop (𝓝 a) :=
    tendsto_const_nhds.congr fun _ => (mul_div_cancel₀ _ (Local.root_pos _).ne').symm
  exact (Local.score_optimal (fair_sample hiid D) hd ht hs hc he
    (Eventually.of_forall hb) ha hw).1

/-- A cap tending to zero suffices for the largest possible gap. -/
theorem vanishing_cap (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => scale D n * S n) atTop (𝓝 c)) :
    let Y : (n : ℕ) → Fin n → Ω → Bool := fun _ i => Xs i
    let R := fun n => Local.thresholdNull P D Y n (quarterCap D n)
    Tendsto (quarterCap D) atTop (𝓝 0) ∧ (∀ n ω, R n ω ∈ Icc 0 (quarterCap D n)) ∧
      Tendsto (fun n => ∫ ω, effect (R n ω) D Xs n (S n) ω ∂P) atTop (𝓝 (Local.gaussianEffect c)) ∧
      Tendsto (fun n => ModelEffect.change (∫ ω, baseCost (R n ω) D Xs n ω ∂P)
        (∫ ω, assessment (R n ω) D Xs n (S n) ω ∂P)) atTop (𝓝 (c / (2 + c))) ∧
      Local.gaussianEffect c < c / (2 + c) := by
  intro Y R
  have hb (n) : 0 ≤ quarterCap D n := by unfold quarterCap; positivity
  have hr (n) : Local.Allowed (quarterCap D n) (R n) :=
    Local.threshold_allowed (D := D) (Y := Y) (n := n) (fair_sample hiid D n) (hb n)
  have ht' := quarterCap_limits ht
  exact ⟨ht'.1, fun n => (hr n).2, Local.policyAverage_limit (fair_sample hiid D) hd ht hs hc he
      (fun n => (hr n).1) (Eventually.of_forall fun n ω => ((hr n).2 ω).1),
    (Local.large_budget (fair_sample hiid D) hd ht hs hc he (Eventually.of_forall hb) ht'.2).1,
    Local.gaussianEffect_upper hc⟩

end Rati.SLT.DiscountProbe.Atom
