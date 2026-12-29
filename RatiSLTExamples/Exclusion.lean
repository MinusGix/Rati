/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExclusionInformation
import RatiSLTExamples.DelayedPower

/-! # Perfect decisions without a learnable nonconstant label

The first two fair actions nominate one of three hidden states.
The demonstrator then uses a positive vanishing discount mismatch,
twice as large when the nomination is correct. The observer can
learn to avoid the true state but cannot reliably answer any
nonconstant question about the state alone.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Exclusion
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan Channel Rati.Math
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {k : ℕ} {t : Row k → Θ}
    {H : ProbePlan} {π : ProbDist Θ ℝ}
variable {α : ℝ}

omit [Fintype Θ] in
theorem vanishes (ha : 0 < α) (t : Row k → Θ) (i : Θ) (s : Stream) :
    Tendsto (fun n => (plans (powerPlan α) t i).pick n (history coord n s))
      atTop (𝓝 0) := by
  refine followup_vanishes (start i) (powerPlan α) (fun a => amplitude t a i) s ?_
  change Tendsto (fun n => decay α (n + 1)) atTop (𝓝 0)
  exact (tendsto_rpow_neg_atTop ha).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

def nominate (a : Row 2) : Fin 3 := if a 0 then 0 else if a 1 then 1 else 2

theorem misses : missesPairs nominate := by
  have h : ∀ i j : Fin 3, ∃ l, i ≠ l ∧ j ≠ l := by decide
  let a : Fin 3 → Row 2 := fun i n =>
    if n = 0 then decide (i = 0) else decide (i = 1)
  have he : ∀ i, nominate (a i) = i := by decide +revert
  intro i j
  obtain ⟨l, hi, hj⟩ := h i j
  exact ⟨a l, by rwa [he], by rwa [he]⟩

theorem three_state (ha : α ∈ Ioc (0 : ℝ) (1 / 2)) :
    let H := powerPlan α
    let π : ProbDist (Fin 3) ℝ := ProbDist.uniform
    let K := records H nominate
    (∀ i j, ¬ (plans H nominate i).actionLaw 1 ⟂ₘ (plans H nominate j).actionLaw 1) ∧
      (∃ d, learnsAction π (plans H nominate) (fun _ => 1) safe d) ∧
      Tendsto (fun n => (K n).bayesValue π safe) atTop (𝓝 1) ∧
      Tendsto (fun n => (K n).bayesValue π guess) atTop (𝓝 (2 / 3)) ∧
      Tendsto (fun n => mutualInfo π (K n)) atTop (𝓝 (Real.binEntropy (1 / 3))) := by
  have hb := power_bounded ha.1.le
  have hg := power_fair ha.2
  refine ⟨never_separated _ misses,
    compatible_iff_learns.mp (safe_compatible hb hg _ _), avoid_limit hb hg _ _, ?_, ?_⟩
  · simpa using guess_limit hb hg nominate
  simpa using information_limit hb hg nominate

theorem no_label {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (α : ℝ) (g : Fin 3 → B) :
    Tendsto (fun n => (records (powerPlan α) nominate n).deficiency (Channel.ofDet g))
      atTop (𝓝 0) ↔ ∀ i j, g i = g j :=
  labels_iff_constant _ misses g

variable [Nontrivial Θ]

theorem safe_threshold (ha : 0 ≤ α) (hp : ∀ i, 0 < π i) (t : Row k → Θ) :
    Tendsto (fun n => (records (powerPlan α) t n).bayesValue π safe)
      atTop (𝓝 1) ↔ α ≤ 1 / 2 := by
  refine ⟨fun ht => ?_, fun hg => avoid_limit (power_bounded ha) (power_fair hg) _ _⟩
  by_contra hg
  have hf (s : Stream) : ¬ (powerPlan α).Growing coord s :=
    mt (power_growing_iff α coord s).mp hg
  have hv : compatible π (plans (powerPlan α) t) (fun _ => 1) safe :=
    decision_success_iff.mp (by rwa [safe_value])
  exact no_safe_choice hp
    ((followup_noGrowth start (power_bounded ha) hf (amplitude t)).mp hv)

theorem learning_threshold (ha : 0 ≤ α) (hp : ∀ i, 0 < π i) (t : Row k → Θ) :
    (∃ d, learnsAction π (plans (powerPlan α) t) (fun _ => 1) safe d) ↔ α ≤ 1 / 2 := by
  rw [← value_iff_learns, safe_value]
  exact safe_threshold ha hp t

end Rati.SLT.DiscountProbe.Exclusion
