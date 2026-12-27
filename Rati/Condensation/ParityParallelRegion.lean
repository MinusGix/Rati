/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelModel
import Rati.Condensation.ParityProtocolMarks

/-!
# The full region of separate-message budgets

Two numbers suffice even if each observation block has a different
budget. The two laws can be binary, or both copies of one ternary law.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority TwoReader

variable (n : Noise) {z t : ℝ × ℝ × ℝ}

/-- Actual excesses when both laws may be chosen. -/
def attainable : Set (ℝ × ℝ × ℝ) :=
  protocol.attainable n

theorem of_available {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V}
    (h : z ∈ available n μ ν) : z ∈ attainable n :=
  protocol.of_available h

theorem reduction : Protocol.Marks protocol n (markCosts n) where
  lower := by
    rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,_,push,dec,h,rfl⟩
    exact compress_widths push dec h
  realize := marks n

theorem binary {q r : ℝ} (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    ∃ μ ν : Law Bool, markCosts n q r ∈ available n μ ν :=
  (reduction n).binary a b

theorem common {q r : ℝ} (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    ∃ μ : Law (Option Bool), markCosts n q r ∈ available n μ μ :=
  (reduction n).common a b

theorem attainable_marks {q r : ℝ} (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1) :
    markCosts n q r ∈ attainable n :=
  (reduction n).attainable a b

/-- Simultaneous feasibility of the three possibly unequal budgets. -/
def feasible (t : ℝ × ℝ × ℝ) : Prop := protocol.feasible n t

theorem budget_iff :
    feasible n t ↔
      ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, markCosts n q r ≤ t :=
  (reduction n).budget_iff

/-- A different binary law for each reader suffices for the entire region. -/
theorem binary_iff : feasible n t ↔ ∃ (μ ν : Law Bool), ∃ z ∈ available n μ ν, z ≤ t :=
  (reduction n).binary_iff

/-- The same ternary law works on both sides for any feasible triple. -/
theorem common_iff :
    feasible n t ↔ ∃ (μ : Law (Option Bool)), ∃ z ∈ available n μ μ, z ≤ t :=
  (reduction n).common_iff

end Rati.Condensation.NoisyParity.Masks.Parallel
