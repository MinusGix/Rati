import Rati.Condensation

/-! General condensation, minimax decision guarantees, disclosure, and universal archives. -/

open Rati.Condensation

namespace CondensationExamples

namespace Decisions
open Rati.Learning TwoReader Experiment

variable {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {v t : ℝ}

/-- Even if each task uses its own length and randomized code, one
deterministic file per length meets the same loss bound for every
bounded task. -/
example (h : ∀ ε : ℝ, 0 < ε →
    ∀ (prior : ProbDist E ℝ) (u : E → D → ℝ), Channel.UnitPayoff u →
      ∃ (k : ℕ) (_ : NeZero k) (B : Type) (_ : Fintype B) (L : Channel E (B × Fin k) ℝ),
        Published μ x k (v+ε) L ∧ K.bayesValue prior u - L.bayesValue prior u ≤ t+ε)
    (n : ℕ) [NeZero n] :
    ∃ f : PublicTable E (Alphabet E D) n,
      objective (μ.iid n) (words n x) f ≤ n * v +
        publicationCost (Fintype.card E) (Fintype.card D) n ∧
      Protects ((μ.iid n).push_id.withIndex f) K t :=
  (separate_blocks_iff.mpr h).deterministic n

/-- A single task detects the full loss against every competing
experiment at the budget. Above the floor it prices all three bills
even when the designer changes the budget. -/
example (b : singleRate μ x < v) :
    ∃ c prior u, Experiment.Support μ x K v (minimumError μ x K v) c prior u :=
  prices K b

/-- One fixed weighting of the two readers and their union gives
the same lower bound as charging the worst of the three bills. -/
example (a : 0 ≤ t) : ∃ w, SupportsPrice μ x K t (minimumPrice μ x K t) w :=
  word_weights μ x K a

example (a : 0 ≤ t) :
    IsGreatest (Set.range (weightedPrice μ x K t)) (minimumPrice μ x K t) :=
  worst_weighted μ x K a

open Histogram in
/-- For any weighting chosen before the law, a deterministic table
serves all laws with logarithmic total overhead. -/
example [Nonempty E] (x : Bool → E → X) (K : Channel E D ℝ)
    (a : 0 ≤ t) (w : ProbDist (Option Bool) ℝ) (n : ℕ) [NeZero n] :
    ∃ (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      ∀ μ : Law E,
        (∀ e, tvDist (K e) (R.comp ((μ.iid n).push_id.withIndex f) e) ≤ t) ∧
        w.expect (account (excesses (μ.iid n) (words n x) (raw (words n x) f))) ≤
          n * weightedPrice μ x K t w + weightedFee (Fintype.card E) (Fintype.card D) n := by
  obtain ⟨f, R, _, _, h⟩ := weighted_archive x K a w n
  exact ⟨f, R, fun μ => ⟨(h μ id).2.1, (h μ id).2.2.2.2⟩⟩

open Histogram in
/-- A single simulator for the actual marked state, fixed even
before the choice of hidden source. At zero tolerance it produces
the exact target row. -/
example [Nonempty E] (x : Bool → E → X) (K : Channel E D ℝ)
    (n : ℕ) [NeZero n] :
    ∃ (f : Sample E n → Sample E n) (R : Channel (Sample E n × Fin n) D ℝ),
      ∀ {F : Type} [Fintype F] (ν : Law F) (p : F → E),
        let z := f ∘ Law.word n p
        let y := fun i => x i ∘ p
        R.comp ((ν.iid n).push_id.withIndex z) = onStates K p ∧
        objective (ν.iid n) (words n y) z ≤ n * minimumPrice ν y (onStates K p) 0 +
          designOverhead (Fintype.card E) (Fintype.card D) n := by
  obtain ⟨f, R, h⟩ := design_table x K (le_refl 0) n
  exact ⟨f, R, fun {_} _ ν p => ⟨h.exact_read ν p, h.upper le_rfl ν p⟩⟩

open Histogram in
/-- Even when the largest bill can switch, the empirical optimum
underestimates the target in expectation by at most N − 1 nats in total. -/
example (a : 0 ≤ t) (n : ℕ) [NeZero n] :
    n * minimumPrice μ x K t ≤
      (μ.iid n).p.expect (fun z => n * designPrice x K t (Law.empirical z)) +
        (Fintype.card E - 1 : ℝ) :=
  empirical_floor μ x K n a

section Disclosure
variable {G : Type} [Fintype G] {ρ : Law G} {p : G → E} {r : Option Bool → ℝ}

omit [Nonempty D] in
/-- Give the target output to both readers and solve ordinary condensation.
All three budget coordinates shift by conditional information. -/
example (h : ρ.Push μ p) (d : G → D) :
    r ∈ Budgets μ x (h.observe d) 0 ↔
      r - disclosure x h d ∈ unconstrained ρ (augmented x p d) := by
  rw [budgets_zero, disclosure_iff]

end Disclosure

section Fitting
open Histogram Histogram.Fitting

/-- Either the upward bias divided by the square root vanishes
uniformly or one fixed source witnesses the failure at every length
up to a constant. This tests the fitted price. -/
example (a : 0 ≤ t) :
    ¬ SmallBias (designPrice x K t) ↔ ∃ P, RootGap (designPrice x K t) P :=
  design_dichotomy x K a

end Fitting

end Decisions

namespace Visible
open Rati.Learning TwoReader Histogram Filter

/-- Choose one table before any hidden source or its probabilities.
Its public file also reproduces the experiment at every sample length. -/
example (X : Type) [Fintype X] [Nonempty X] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ s : Sample (X × X) n → Label (X × X) n, Archive s (n * ε) :=
  archive_limit X he

/-- The entire sequence of encoders is fixed before the source.
The overhead divided by the square root of the length tends to zero
uniformly, with a logarithmic bound at every fixed law. -/
example (X : Type) [Fintype X] [Nonempty X] :
    let d := Fintype.card (X × X)
    ∃ z : Tables (X × X), (∀ n, Archive (z n) (allowance d n)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Archive (z n) (ε * Real.sqrt n)) ∧
      ∀ {F : Type} [Fintype F] (μ : Law F) (x : Bool → F → X),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
          let y := words n x
          let t := z n ∘ Law.word n (reports x)
          worst (μ.iid n) y (raw y t) ∈ Set.Icc (n * singleRate μ x)
            (n * singleRate μ x + coefficient d * Real.log (n + 1 : ℝ) + C) :=
  adaptive_archive X

/-- Even if an outcome is absent from the sample, evaluating the
optimum at the empirical law costs at most a constant in expectation. -/
example {E X : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, [NeZero n] →
      (μ.iid n).p.expect (fun w => n * rate x (Law.empirical w)) ≤ n * singleRate μ x + C :=
  empirical_rate μ x

end Visible

end CondensationExamples
