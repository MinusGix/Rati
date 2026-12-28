/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLearnability
import Rati.Learning.PredictionTail
import Rati.Learning.StatisticStopping

/-!
# Learning the mask decision and stopping on a single report stream

An estimate can stabilize even at the crossing. At that population a
uniformly safe decision has probability at most twice its error budget of
ever speaking. A positive error allowance buys exponential stopping tails
everywhere else, while zero error forces permanent abstention everywhere.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority Filter Topology Classification MeasureTheory
variable {X : Type} [Fintype X]

theorem mask_local (P : Population X) :
    LocalMenu (reportChannel X) maskAnswer (reportChannel X P) 1 ↔ P.n.p ≠ star.p :=
  ((noiseStatistic X).localMenu_one_iff (Classification.above star.p) P).trans (mask_separated P)

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Empirical reports suffice to stabilize almost surely. The last-mistake
time has an exponential tail exactly off the transition. -/
theorem mask_stabilizes (P : Population X) {g : ℕ → ℝ} (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ D : Reports (X × X) Bool, Stabilizes (reportChannel X) maskAnswer D ∧
      (∀ Q : Population X, WeightedErrors g fun n =>
        ((reportChannel X Q).iid n).chance (fun w => D n w ≠ maskAnswer Q)) ∧
      ∀ Q : Population X, (∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        (reportChannel X Q).stream.real ((D.correct (maskAnswer Q)).laterFailure n) ≤ b^n)
          ↔ Q.n.p ≠ star.p := by
  obtain ⟨D,hD,hw,he⟩ := (mask_learnable P).stabilizes hinf hsub
  exact ⟨D,hD,hw,fun Q => (D.last_error _ _ Q).trans ((he Q).trans (mask_separated Q))⟩

theorem mask_last_error_at_crossing {D : Reports (X × X) Bool}
    (h : Stabilizes (reportChannel X) maskAnswer D)
    (P : Population X) (he : P.n.p = star.p) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, b^n <
      (reportChannel X P).stream.real ((D.correct false).laterFailure n) := by
  have ht : maskAnswer P = false := by simp [maskAnswer,Classification.above,Population.noise,he]
  rw [← ht]
  exact h.slow (fun hs => (mask_separated P).mp hs he) hb

variable {D : Decision (X × X) Bool} {δ : ℝ}

theorem mask_coverage (h : Safe (reportChannel X) maskAnswer D δ)
    (P : Population X) (he : P.n.p = star.p) :
    D.coverage (reportChannel X P) ≤ 2 * δ :=
  h.coverage_le fun hl => (mask_local P).mp hl he

theorem mask_no_exact (h : Safe (reportChannel X) maskAnswer D 0) (P : Population X) :
    D.coverage (reportChannel X P) = 0 := by
  obtain ⟨z,hz,hz'⟩ := exists_between Experiment.critical.small
  let n : Noise := ⟨z,Experiment.critical.pos.trans hz,hz'⟩
  apply (noiseStatistic X).no_exact (g := Classification.above star.p) h
    (u := P.change Experiment.critical) (v := P.change n) _ P
  change Classification.above star.p star.p ≠ Classification.above star.p z
  simp [Classification.above,show star.p < z from hz]

/-- A single procedure, fixed before the noise or either hidden bit map
is known. It makes no assertion of termination at the transition. -/
theorem mask_stopping (X : Type) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    ∃ D : Decision (X × X) Bool, Safe (reportChannel X) maskAnswer D δ ∧
      IsStoppingTime (sampleFiltration (X × X)) D.answers.first ∧
      ∀ P : Population X, P.n.p ≠ star.p →
        (∀ᵐ x ∂(reportChannel X P).stream, D.answers.first x < ⊤) ∧
        (∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, (reportChannel X P).stream.real
          {x | (n : WithTop ℕ) < D.answers.first x} ≤ b^n) ∧
        (reportChannel X P).stream.real {x | D.firstAnswer x ≠ some (maskAnswer P)} ≤ δ := by
  have h := Dyadic.safe (reportChannel X) maskAnswer hδ
  refine ⟨_,h,PrefixEvent.stopping _,fun P hP => ?_⟩
  have he := ((mask_local P).mpr hP).answers hδ
  exact ⟨(PrefixEvent.first_ae_iff _ _).mpr he.ever,he.first_tail,h.error P he.ever⟩

end Rati.Condensation.NoisyParity.Refined.Fit
