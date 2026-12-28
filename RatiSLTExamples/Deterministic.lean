/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryGuard
import RatiSLTExamples.OneCut

/-! # A deterministic guard where every single threshold fails

The same rule works across the full adjusted dominant regime for
each positive power, with the same price and equality case as the
randomized rule. It can depend on the order of actions in the record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {p b : ℝ}
variable {S : ℕ → ℝ} {c : ℝ}

theorem deterministic_guarantee (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hl : Tendsto (fun n => S n * Real.log (time (D n)) / root (D n)) atTop (𝓝 0))
    (hc : c < leastGap p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := binaryGuard D Y E p
    (∀ n, Retention (H n) ∧ BinaryRule (H n)) ∧
    (∀ᶠ n in atTop, c < decisionGap P D Y E S p n (H n) / probePrice D p n) ∧
    (Tendsto (fun n => decisionGap P D Y E S p n (H n) / probePrice D p n)
        atTop (𝓝 (leastGap p)) ↔
      Tendsto (fun n => S n / probePrice D p n) atTop (𝓝 (leastPrice p))) := by
  have hg := (adjusted_growth_iff ht hs).mpr hl
  have hx := fair_sample hiid D
  exact ⟨fun n => binaryGuard_valid (hx n) _ _,
    (binary_guarantee hx hd ht hg hs zero_lt_one (one_log_bound D) hp hc).mono fun _ hi => hi.1,
    binary_sharp_iff hx hd ht hg hs zero_lt_one (one_log_bound D) hp⟩

theorem beyond_one_cut (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hl : p ≤ 1 / 4) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let H := binaryGuard D Y E p
    (¬ ∃ U, ThresholdGuarantee P D Y E p U) ∧
    (∀ n, Retention (H n) ∧ BinaryRule (H n)) ∧
    (∀ S : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ S n) →
      Tendsto (atomSize D (adjustedAtom D E S)) atTop atTop →
      SaddleFloor P D Y E S p H) := by
  have hx := fair_sample hiid D
  refine ⟨one_cut_small hiid hd ht hp hl, fun n => binaryGuard_valid (hx n) _ _, ?_⟩
  intro S hs hg c hc
  exact (binary_guarantee hx hd ht hg hs zero_lt_one (one_log_bound D) hp hc).mono fun _ hi => hi.1

end Rati.SLT.DiscountProbe.Atom
