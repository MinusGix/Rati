/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPopulation
import Rati.Condensation.ParityAbstention
import Rati.Learning.ThresholdClassification

/-!
# Learning whether independent masks improve the one-pair price

For every fixed nonempty model of finite report pairs the uniform
guarantee is one half at every sample size. One deterministic
decision is consistent at every population and exponentially
accurate away from the exact transition. Every consistent
decision has subexponential accuracy at the transition itself.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority Filter Topology Classification
variable {X : Type}

/-- The true answer is the strict price comparison, with ties
counted as no improvement. -/
def maskAnswer (P : Population X) := Classification.above star.p P.noise

theorem maskAnswer_iff (P : Population X) : maskAnswer P = true ↔ Helps P.n := by
  rw [maskAnswer,Classification.above,decide_eq_true_eq,Population.noise,helps_iff]

theorem Population.near_critical (P : Population X) :
    range (Population.noise (X := X)) ∈ 𝓝 star.p := by
  rw [P.noise_range]
  exact Ioo_mem_nhds Experiment.critical.pos Experiment.critical.small

variable [Fintype X]

/-- One witness ensures the report alphabet can model noisy parity.
The rule has to work over *all* populations on that alphabet. -/
theorem mask_uniform (P : Population X) (N : ℕ) (b : ℝ) :
    (∃ C : Classification.Rule (Fin N → X × X) Bool,
      UniformSuccess (reportChannel X) maskAnswer C b) ↔ b ≤ 1 / 2 :=
  (noiseStatistic X).threshold_uniform P.near_critical P N b

theorem mask_learnable (P : Population X) :
    Learnable (reportChannel X) maskAnswer :=
  (noiseStatistic X).threshold_learnable P star.p

theorem mask_separated (P : Population X) :
    SeparatedAt (reportChannel X) maskAnswer P ↔ P.n.p ≠ star.p :=
  (noiseStatistic X).threshold_separated P.near_critical P

/-- A single deterministic procedure for each prescribed sublinear
diverging exponent. It uses only empirical frequencies of reports. -/
theorem mask_rates (P : Population X) {g : ℕ → ℝ} (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ D : ℕ → ProbDist (X × X) ℝ → Bool,
      Consistent (reportChannel X) maskAnswer (decideFrequencies D) ∧
      (∀ Q : Population X, ∀ᶠ N in atTop, 1 - Classification.rate (X × X) g N ≤
        (decideFrequencies D N).response (reportChannel X Q).prob (maskAnswer Q)) ∧
      ∀ Q : Population X, ExponentialAt (reportChannel X) maskAnswer (decideFrequencies D) Q ↔
        Q.n.p ≠ star.p := by
  obtain ⟨D,hc,hb,he⟩ := (mask_learnable P).deterministic hinf hsub
  exact ⟨D,hc,hb,fun Q => (he Q).trans (mask_separated Q)⟩

theorem slow_at_crossing {C : Procedure (X × X) Bool}
    (h : Consistent (reportChannel X) maskAnswer C)
    (P : Population X) (he : P.n.p = star.p) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ N in atTop, (C N).response (reportChannel X P).prob false < 1 - b^N := by
  have eq : maskAnswer P = false := by simp [maskAnswer,Classification.above,Population.noise,he]
  rw [← eq]
  exact h.slow (fun hs => (mask_separated P).mp hs he) hb

end Rati.Condensation.NoisyParity.Refined.Fit
