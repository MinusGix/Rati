/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramArchive
import Rati.Learning.DecisionCertificate

/-!
# Testing exact statistical reuse with one decision problem

Treat the two separating laws as states of a finite experiment.
Matching the value of its posterior forecast already tests recovery
of the full sample law throughout the simplex.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

open Channel

variable {E Y A : Type} [Fintype E] [Fintype Y] [Fintype A] [Nonempty A]
    {P Q : ProbDist E ℝ} {n : ℕ} {prior : ProbDist Bool ℝ}

/-- Restriction of the full experiment to two hypotheses. -/
def comparison (P Q : ProbDist E ℝ) (n : ℕ) : Channel Bool (Sample E n) ℝ :=
  ⟨fun i => if i then Q.iid n else P.iid n⟩

theorem Separates.compare (h : Separates P Q) (K : Channel (Sample E n) Y ℝ) :
    (K.comp (comparison P Q n)).BlackwellDominates (comparison P Q n) ↔ Retains K := by
  have : Nonempty E := (show Law E from ⟨P,h.1⟩).nonempty
  rw [← h.iff_retains]
  constructor
  · rintro ⟨D,g⟩
    have e (i) := congrArg (fun T : Channel Bool (Sample E n) ℝ => T i) g
    exact ⟨D,e false,e true⟩
  rintro ⟨D,a,b⟩
  refine ⟨D,?_⟩
  ext i w
  cases i
  · exact congrArg (fun t => t.prob w) a
  exact congrArg (fun t => t.prob w) b

/-- One fixed prior and payoff table. For every finite readout,
equality of the best expected rewards must decide exact reuse under
all categorical laws. -/
def Checks (P Q : ProbDist E ℝ) (n : ℕ) (prior : ProbDist Bool ℝ) (u : Bool → A → ℝ) : Prop :=
  ∀ {Y : Type} [Fintype Y] (K : Channel (Sample E n) Y ℝ),
    (K.comp (comparison P Q n)).bayesValue prior u = (comparison P Q n).bayesValue prior u ↔
      (K.comp (experiment E n)).BlackwellDominates (experiment E n)

theorem Separates.checks_iff (h : Separates P Q) (u : Bool → A → ℝ) :
    Checks P Q n prior u ↔ DecisionTest.Certifies (comparison P Q n) prior u := by
  have : Nonempty E := (show Law E from ⟨P,h.1⟩).nonempty
  constructor
  · intro c Y _ L d k
    obtain ⟨K,rfl⟩ := d
    have b : (comparison P Q n).BlackwellDominates (K.comp (comparison P Q n)) := ⟨K,rfl⟩
    rw [h.compare,← reuse_iff,← c K]
    exact le_antisymm (b.optimum_le (weighted prior u)) k
  intro c Y _ K
  have b : (comparison P Q n).BlackwellDominates (K.comp (comparison P Q n)) := ⟨K,rfl⟩
  rw [reuse_iff,← h.compare]
  exact ⟨fun e => c _ b e.ge,fun r => le_antisymm
    (b.optimum_le (weighted prior u)) (r.optimum_le (weighted prior u))⟩

theorem Separates.forecast (h : Separates P Q) (n : ℕ) (p : ∀ i, 0 < prior i) :
    Checks P Q n prior (DecisionTest.forecast (comparison P Q n) prior) := by
  have : Nonempty E := (show Law E from ⟨P,h.1⟩).nonempty
  rw [h.checks_iff]
  exact DecisionTest.forecast_certifies _ p

end Rati.Condensation.TwoReader.Histogram
