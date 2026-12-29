/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.RandomizedLimit
import Rati.Learning.SampleStream
import Rati.Learning.PanelConsistency
import Rati.Learning.IndependentProduct

/-!
# Consistency after sending randomized reports

A randomized experiment can be used by a deterministic observer
of the input. The same decoder works for every parameter.
For a panel, independent local answer channels give a product law.
-/

noncomputable section
namespace Rati.Learning.Panel.RandomReport
open Filter Set MeasureTheory
open scoped Topology

variable {Θ D : Type*} {Y Z : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    [MetricSpace D] {F : Θ → D} {K : ∀ i, Θ → ProbDist (Y i) ℝ} {d : ∀ i, Y i → D}

/-- Derandomize using a shrinking ball containing a strict majority
of conditional reports. This step needs no compactness or regularity. -/
theorem input (p : ∀ i, Θ → ProbDist (Z i) ℝ)
    (g : ∀ i, Z i → ProbDist (Y i) ℝ) (h : Experiments.Consistent K F d)
    (e : ∀ i x, (p i x).bind (g i) = K i x) :
    ∃ a : ∀ i, Z i → D, Experiments.Consistent p F a := by
  let _ : MeasurableSpace D := borel D
  let _ : BorelSpace D := ⟨rfl⟩
  let _ : ∀ i, MeasurableSpace (Y i) := fun _ => ⊤
  let _ : ∀ i, MeasurableSingletonClass (Y i) := fun _ => ⟨fun _ => trivial⟩
  let M (i : ℕ) (z : Z i) := (g i z).toPMF.toMeasure.map (d i)
  have hm (i : ℕ) (z : Z i) : IsProbabilityMeasure (M i z) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable (d i)).aemeasurable).mpr inferInstance
  refine ⟨fun i z => RandomConcentration.center (M i z) i, fun x => ?_⟩
  suffices a : RandomConcentration (fun i => p i x) M (F x) from a.deterministic
  intro ε hε
  refine (h x ε hε).congr fun i => ?_
  rw [Experiments.error, ← e, ProbDist.chance, ProbDist.expect_bind]
  apply congrArg
  funext z
  have hs : MeasurableSet {v | ε ≤ dist v (F x)} :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet
  unfold M
  rw [measureReal_def, Measure.map_apply (measurable_of_countable _) hs]
  change (g i z).chance (fun y => ε ≤ dist (d i y) (F x)) =
    ((g i z).toPMF.toMeasure {y | ε ≤ dist (d i y) (F x)}).toReal
  rw [ProbDist.measure_chance, ENNReal.toReal_ofReal (ProbDist.chance_nonneg _ _)]

variable {U A : Type*} [Fintype U] [Fintype A] {N : ℕ}

/-- The population mixture is taken separately for each respondent. -/
def independent (p : ProbDist U ℝ) (G : Fin N → Channel U A ℝ) :=
  ProbDist.pi fun j => p.bind (G j).kernel

theorem pi_bind (p : Fin N → ProbDist U ℝ) (G : Fin N → Channel U A ℝ) :
    (ProbDist.pi p).bind (fun w => ProbDist.pi fun j => G j (w j)) =
      ProbDist.pi (fun j => (p j).bind (G j).kernel) := by
  ext a
  rw [ProbDist.bind_apply]
  exact ProbDist.expect_pi_prod p (fun j x => G j x (a j))

theorem independent_bind (p : ProbDist U ℝ) (G : Fin N → Channel U A ℝ) :
    (p.iid N).bind (fun w => ProbDist.pi fun j => G j (w j)) = independent p G := by
  exact pi_bind (fun _ => p) G

variable {E : ℕ → Type*} [∀ k, Fintype (E k)] [∀ k, DecidableEq (E k)]
    {P : Design Θ E} {n m : ℕ → ℕ}

theorem read_panel (G : ∀ i, Fin (m i) → Channel (E (n i)) (Y i) ℝ)
    {a : ∀ i, (Fin (m i) → Y i) → D}
    (h : Experiments.Consistent (fun i x => independent (P.law (n i) x) (G i)) F a) :
    ∃ R : Estimator E D n m, Consistent P F R :=
  input (fun i x => (P.law (n i) x).iid (m i))
    (fun i w => ProbDist.pi fun j => G i j (w j)) h (fun _ _ => independent_bind _ _)

end Rati.Learning.Panel.RandomReport
