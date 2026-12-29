/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PairedPlan

/-! # Comparable mismatch schedules with the same panel counts

The mismatch decreases strictly even within each two-panel
block. At any panel the two designs differ by at most a factor
of two.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}
variable {a b : ℕ → ℝ}
variable {L : ℕ → ℝ}

theorem PairedPlan.regular (h : PairedPlan L N D)
    (ha : ∀ i, a i ≤ 2 * D i) (hb : ∀ i, D i / 2 ≤ b i) (hab : ∀ i, b i < a i) :
    StrictAnti (alternate a b) ∧ Vanishing (oneSign (pairCounts N) (alternate a b)) := by
  have h₀ (i) : 0 < b i := (half_pos (h.positive i)).trans_le (hb i)
  constructor
  · refine strictAnti_nat_of_succ_lt fun n => ?_
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [alternate_odd, alternate_even]
      exact hab i
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, alternate_even, alternate_odd]
    linarith only [ha (i + 1), h.decrease i, hb i]
  have hp (n) : 0 < alternate a b n := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [alternate_even]
      exact (h₀ i).trans (hab i)
    rw [alternate_odd]
    exact h₀ i
  refine ⟨.of_forall hp, tendsto_order.mpr
    ⟨fun _ hr => .of_forall fun n => hr.trans (hp n), fun r hr => ?_⟩⟩
  obtain ⟨m, hm⟩ := eventually_atTop.mp ((tendsto_order.mp h.limit).2 (r / 2) (half_pos hr))
  refine eventually_atTop.mpr ⟨2 * m, fun n hn => ?_⟩
  change alternate a b n < r
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [alternate_even]
    linarith only [ha i, hm i (by omega)]
  rw [alternate_odd]
  linarith only [hab i, ha i, hm i (by omega)]

theorem PairedPlan.two_regular (h : PairedPlan L N D) :
    StrictAnti (twoScales D) ∧ Vanishing (oneSign (pairCounts N) (twoScales D)) :=
  h.regular (fun _ => le_rfl) (fun _ => le_rfl) fun i => by
    linarith only [h.positive i]

theorem PairedPlan.close_regular (h : PairedPlan L N D) :
    StrictAnti (closeScales N D) ∧ Vanishing (oneSign (pairCounts N) (closeScales N D)) := by
  have hh (i) := near_bounds (h.people i) (h.positive i)
  exact h.regular (fun i => (hh i).2.2.2.1) (fun i => (hh i).1)
    (fun i => (hh i).2.1.trans (hh i).2.2.1)

theorem PairedPlan.comparable (h : PairedPlan L N D) (n : ℕ) :
    closeScales N D n ∈ Icc (twoScales D n / 2) (2 * twoScales D n) := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := near_bounds (h.people i) (h.positive i) <;>
    simp only [closeScales, twoScales, alternate_even, alternate_odd, mem_Icc] <;>
    constructor <;> linarith only [h₁, h₂, h₃, h₄, h.positive i]

theorem signBudget_mono (N : ℕ → ℕ) (D : ℕ → ℝ) : Monotone (signBudget N D) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [signBudget_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem two_scales_budget (N : ℕ → ℕ) (D : ℕ → ℝ) (n : ℕ) :
    signBudget (pairCounts N) (twoScales D) (2 * (n + 1)) =
      signBudget (pairCounts N) (twoScales D) (2 * n) + 5 * N n * D n ^ 2 := by
  rw [twoScales, pair_budget]
  ring

theorem PairedPlan.budget_grows (h : PairedPlan L N D) (n : ℕ) :
    (n : ℝ) ≤ signBudget (pairCounts N) (twoScales D) (2 * n) := by
  induction n with
  | zero => simp [signBudget]
  | succ n ih =>
    rw [two_scales_budget, Nat.cast_succ]
    have hu : D n ^ 10 ≤ D n ^ 2 := pow_le_pow_of_le_one (h.positive n).le
      (by linarith only [h.small n]) (by decide)
    linarith only [ih, (h.counts n).1,
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (N n))]

theorem PairedPlan.diverges (h : PairedPlan L N D) :
    Tendsto (signBudget (pairCounts N) (twoScales D)) atTop atTop ∧
    Tendsto (signBudget (pairCounts N) (closeScales N D)) atTop atTop := by
  have hz (d : ℕ → ℝ) (hs : ∀ n : ℕ, (n : ℝ) ≤ signBudget (pairCounts N) d (2 * n)) :
      Tendsto (signBudget (pairCounts N) d) atTop atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact eventually_atTop.mpr ⟨2 * n, fun i hi => (hn.le.trans (hs n)).trans
      (signBudget_mono _ _ hi)⟩
  exact ⟨hz _ h.budget_grows, hz _ fun n =>
    (h.budget_grows n).trans_eq (paired_budgets h.people h.positive n).symm⟩

end Rati.SLT.DiscountProbe.FreshPanel
