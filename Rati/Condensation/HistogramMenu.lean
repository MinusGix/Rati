/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramDecision

/-!
# Minimum number of actions in a single archive test

Storing an optimal action preserves the value of the test.
Conversely every distinct posterior on the two hypotheses can
be named by a histogram. The two bounds meet exactly.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

open Channel

variable {E A : Type} [Fintype E] [Fintype A] [Nonempty A]
    {P Q : ProbDist E ℝ} {n : ℕ} {prior : ProbDist Bool ℝ}

/-- Any single certifying task needs this many actions, even if
we allow arbitrary real rewards and a different choice of test laws. -/
theorem Checks.card [Nonempty E] {u : Bool → A → ℝ} (c : Checks P Q n prior u) :
    Nat.choose (Fintype.card E + n - 1) n ≤ Fintype.card A := by
  classical
  let B := comparison P Q n
  obtain ⟨g,e⟩ := DecisionTest.optimal_rule B prior u
  have d : B.BlackwellDominates ((Channel.ofDet g).comp B) := ⟨_,rfl⟩
  have eq : ((Channel.ofDet g).comp B).bayesValue prior u = B.bayesValue prior u := by
    refine le_antisymm (d.optimum_le (weighted prior u)) ?_
    refine le_trans ?_ (payoff_le_optimum _ _ _root_.id)
    rw [DecisionTest.det_payoff,Function.id_comp]
    exact e.le
  exact ((reuse_iff _).mp ((c (Channel.ofDet g)).mp eq)).card

theorem Separates.answers (h : Separates P Q) (n : ℕ) (p : ∀ i, 0 < prior i) :
    Fintype.card (DecisionTest.Answers (comparison P Q n) prior) =
      Nat.choose (Fintype.card E + n - 1) n := by
  classical
  have : Nonempty E := (show Law E from ⟨P,h.1⟩).nonempty
  refine le_antisymm ?_ (Checks.card (u := DecisionTest.forecast (comparison P Q n) prior)
    (P := P) (Q := Q) (prior := prior) (h.forecast n p))
  obtain ⟨s,D,b⟩ := compact_archive E n
  let B := comparison P Q n
  have d : ((Channel.ofDet s).comp B).BlackwellDominates B :=
    (h.compare _).mpr (h.retains (b P) (b Q))
  choose f pos eq using DecisionTest.Answers.represented B prior
  have inj : Function.Injective (s ∘ f) := by
    intro a c e
    have t := DecisionTest.posterior_of_recovery s d (pos a) (pos c) e
    exact DecisionTest.Answers.injective B prior ((eq a).symm.trans (t.trans (eq c)))
  simpa [B] using Fintype.card_le_of_injective _ inj

/-- The exact minimum can be attained by a single bounded
quadratic score. The menu is chosen before the encoder. -/
theorem Separates.menu (h : Separates P Q) (n : ℕ) (p : ∀ i, 0 < prior i) :
    IsLeast {m : ℕ | ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A) (u : Bool → A → ℝ),
      Fintype.card A = m ∧ UnitPayoff u ∧ Checks P Q n prior u}
      (Nat.choose (Fintype.card E + n - 1) n) := by
  have : Nonempty E := (show Law E from ⟨P,h.1⟩).nonempty
  let B := comparison P Q n
  refine ⟨⟨DecisionTest.Answers B prior,_,_,DecisionTest.forecast B prior,
    h.answers n p,DecisionTest.forecast_unit B prior,h.forecast n p⟩,?_⟩
  rintro _ ⟨A,i,j,u,rfl,_,c⟩
  exact c.card

end Rati.Condensation.TwoReader.Histogram
