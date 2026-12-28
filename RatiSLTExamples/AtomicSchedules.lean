/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeDesign
import RatiSLTExamples.AtomicReward
import RatiSLTExamples.Schedules

/-! # How fast can irrationality vanish with a true reward atom? -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {ρ α : ℝ}

def Gap (P : Measure Ω) (Y : ℕ → Ω → ℝ) :=
  TendstoInMeasure P (fun n ω => Y n ω / ∫ ω, Y n ω ∂P) atTop (fun _ => 0)

theorem gap_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hρ : 0 < ρ) (hd : ∀ n i, |D n i| ≤ 1) :
    (Gap P (known ρ D Xs) ↔ Tendsto (fun n => strength (D n)) atTop atTop) ∧
    (Gap P (latent ρ D Xs) ↔ Tendsto (fun n => strength (D n)) atTop atTop) :=
  ⟨((known_rates hiid hρ hd).gap_iff (by norm_num)).trans scale_atTop_iff,
    ((latent_rates hiid hρ hd).gap_iff (by norm_num)).trans scale_atTop_iff⟩

theorem power_gaps (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hρ : 0 < ρ) (ha : 0 ≤ α) :
    (Gap P (known ρ (batch (decay α)) Xs) ↔ α < 1 / 2) ∧
    (Gap P (latent ρ (batch (decay α)) Xs) ↔ α < 1 / 2) ∧
    (Gap P (known ρ (cumulative (decay α)) Xs) ↔ α ≤ 1 / 2) ∧
    (Gap P (latent ρ (cumulative (decay α)) Xs) ↔ α ≤ 1 / 2) := by
  obtain ⟨h, h'⟩ := gap_iff hiid hρ (batch_bounded ha)
  obtain ⟨k, k'⟩ := gap_iff hiid hρ (cumulative_bounded ha)
  exact ⟨h.trans (batch_diverges_iff _), h'.trans (batch_diverges_iff _),
    k.trans (cumulative_decay_diverges_iff _), k'.trans (cumulative_decay_diverges_iff _)⟩

theorem subcritical (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hρ : 0 < ρ) (hd : ∀ n i, |D n i| ≤ 1)
    (ha : 0 ≤ α) (ha' : α < 1 / 2)
    (hlo : ∀ n, strength (batch (decay α) n) ≤ strength (D n))
    (hhi : ∀ n, strength (D n) ≤ strength (cumulative (decay α) n)) :
    let T := fun n : ℕ => (n : ℝ) ^ (1 - 2 * α)
    Spike.Rates P (known ρ D Xs) T (3 / 2) 1 ∧ Spike.Rates P (latent ρ D Xs) T (1 / 2) 1 := by
  intro T
  have ht : Tendsto T atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * α)).comp tendsto_natCast_atTop_atTop
  have hc := subcritical_strength_bounds ha ha' hlo hhi
  exact ⟨(known_rates hiid hρ hd).change_scale ht hc, (latent_rates hiid hρ hd).change_scale ht hc⟩

/-- At criticality, retained observations give typical costs
(log n)^(-3 / 2) and (log n)^(-1 / 2) respectively. In their arithmetic
orders, replace 1/log n by log log n / log n. -/
theorem critical (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (hρ : 0 < ρ) :
    let D := cumulative (decay (1 / 2))
    let T := fun n : ℕ => Real.log n
    Spike.Rates P (known ρ D Xs) T (3 / 2) 1 ∧ Spike.Rates P (latent ρ D Xs) T (1 / 2) 1 := by
  intro D T
  have ht : Tendsto T atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hd : ∀ n i, |D n i| ≤ 1 := cumulative_bounded (by norm_num)
  exact ⟨(known_rates hiid hρ hd).change_scale ht critical_strength_bounds,
    (latent_rates hiid hρ hd).change_scale ht critical_strength_bounds⟩

/-- A concrete price on a single retained history. The rare safety
records account for almost all the alternative's mean cost. -/
theorem critical_safety (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) (hρ : 0 < ρ) :
    let Y := latent ρ (cumulative (decay (1 / 2))) Xs
    let s := fun n : ℕ => laplaceScale (1 / 2) (1 + 1 / 4) (Real.log n)
    let A := fun n => {ω | s n ≤ Y n ω}
    (∀ᶠ n in atTop, s n < ∫ ω, Y n ω ∂P) ∧
      Tendsto (fun n => (∫ ω, min (Y n ω) (s n) ∂P) / s n) atTop (𝓝 0) ∧
      Tendsto (fun n => P.real (A n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (∫ ω in A n, Y n ω ∂P) / ∫ ω, Y n ω ∂P) atTop (𝓝 1) := by
  intro Y s A
  have h := (critical hiid hρ).2
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm : ∀ᶠ n in atTop, Measurable (Y n) :=
    Eventually.of_forall (cost_measurable hiid _ _ _)
  have hn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ Y n ω := Eventually.of_forall (cost_nonneg _ _ _ _)
  obtain ⟨he, hf⟩ := h.select ht (d := 1 / 4) (by norm_num) (by norm_num) hm hn
  exact ⟨he, hf, h.rare ht (by norm_num) (by norm_num) hm hn⟩

end Rati.SLT.DiscountProbe.Atom
