/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingLabel
import Rati.Condensation.FittingFinite

/-!
# A sharp test for a square-root fitting gap for public labels
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Function

variable {E X D : Type} [Fintype E] [Fintype D] [DecidableEq D]
    {μ : Law E} {x : Bool → E → X} {s : E → D} {n : ℕ} [NeZero n]

open Experiment Fitting Relative
variable [Nonempty D]

/-- Ties are harmless precisely when the two conditional
surprises agree on every source letter. -/
theorem label_stable (μ : Law E) (a : ∃ i, FactorsThrough (x i) s)
    (b : μ.given s (x false) = μ.given s (x true) → μ.charge s (x false) = μ.charge s (x true)) :
    BoundedBias (designPrice x (Channel.ofDet s) 0) μ.p := by
  let f := designPrice x (Channel.ofDet s) 0
  let v := fun i => μ.charge s (x i)
  have c (Q : ProbDist E ℝ) : ∃ i, f Q ≤ Q.expect (v i) := by
    rcases le_max_iff.mp (label_upper μ a Q) with l|l
    · exact ⟨false,l⟩
    exact ⟨true,l⟩
  have l (i : Bool) : μ.p.expect (v i) ≤ f μ.p := by
    rw [show f μ.p = _ from design_positive x (Channel.ofDet s) 0 μ,μ.expect_charge]
    exact label_lower _ _ _ _
  obtain ⟨i,u⟩ := c μ.p
  have t := (l i).antisymm u
  refine finite_upper v t l (fun j e => ?_) c
  have h := e.trans t.symm
  unfold v at h ⊢
  rw [μ.expect_charge,μ.expect_charge] at h
  rcases i with _|_ <;> rcases j with _|_
  · rfl
  · exact (b h.symm).symm
  · exact b h
  rfl

theorem label_gap_iff (μ : Law E) (a : ∃ i, FactorsThrough (x i) s) :
    RootGap (designPrice x (Channel.ofDet s) 0) μ.p ↔
      μ.given s (x false) = μ.given s (x true) ∧ μ.charge s (x false) ≠ μ.charge s (x true) := by
  constructor
  · intro k
    by_contra h
    exact (label_stable μ a (fun u => Classical.byContradiction fun c => h ⟨u,c⟩)).no_gap k
  rintro ⟨m,l⟩
  obtain ⟨z,e⟩ := Function.ne_iff.mp l
  exact label_gap μ a m z e

theorem label_bounded_iff (μ : Law E) (a : ∃ i, FactorsThrough (x i) s) :
    BoundedBias (designPrice x (Channel.ofDet s) 0) μ.p ↔
      (μ.given s (x false) = μ.given s (x true) → μ.charge s (x false) = μ.charge s (x true)) :=
  ⟨fun h e => Classical.byContradiction fun b => h.no_gap ((label_gap_iff μ a).mpr ⟨e,b⟩),
    label_stable μ a⟩

end Rati.Condensation.TwoReader.Histogram
