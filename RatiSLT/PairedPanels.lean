/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GrowingPanels
import RatiSLT.NearbyResponses

/-! # Accounting for successive pairs of panels

Each block contains m and 4m new people. Both panels report
a single sign per person. The two designs below can use exactly
the same number of people in every panel.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}
variable {a b : ℕ → ℝ}

def alternate {A : Type*} (a b : ℕ → A) (i : ℕ) :=
  if i % 2 = 0 then a (i / 2) else b (i / 2)

@[simp] theorem alternate_even {A : Type*} (a b : ℕ → A) (i : ℕ) :
    alternate a b (2 * i) = a i := by
  rw [alternate, ite_eq_left (by omega), show 2 * i / 2 = i by omega]

@[simp] theorem alternate_odd {A : Type*} (a b : ℕ → A) (i : ℕ) :
    alternate a b (2 * i + 1) = b i := by
  rw [alternate, ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

def pairCounts (N : ℕ → ℕ) := alternate N (fun i => 4 * N i)

def twoScales (D : ℕ → ℝ) := alternate (fun i => 2 * D i) (fun i => D i / 2)

def closeScales (N : ℕ → ℕ) (D : ℕ → ℝ) :=
  alternate (fun i => nearHigh (N i) (D i)) (fun i => nearLow (N i) (D i))

theorem pairCounts_pos (hn : ∀ i, 0 < N i) (n : ℕ) : 0 < pairCounts N n := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa only [pairCounts, alternate_even] using hn i
  simp only [pairCounts, alternate_odd]
  exact Nat.mul_pos (by decide) (hn _)

theorem pair_census (N : ℕ → ℕ) (n : ℕ) : census (pairCounts N) (2 * n) = 5 * census N n := by
  induction n with
  | zero => simp [census]
  | succ n ih =>
    rw [Nat.mul_succ, census_succ, census_succ, ih, census_succ]
    simp only [pairCounts, alternate_even, alternate_odd]
    omega

theorem pair_budget (N : ℕ → ℕ) (a b : ℕ → ℝ) (n : ℕ) :
    signBudget (pairCounts N) (alternate a b) (2 * (n + 1)) =
      signBudget (pairCounts N) (alternate a b) (2 * n) + N n * (a n ^ 2 + 4 * b n ^ 2) := by
  rw [Nat.mul_succ, signBudget_succ, signBudget_succ]
  simp only [pairCounts, alternate_even, alternate_odd, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem paired_budgets (hn : ∀ i, 0 < N i) (hd : ∀ i, 0 < D i) (n : ℕ) :
    signBudget (pairCounts N) (closeScales N D) (2 * n) =
      signBudget (pairCounts N) (twoScales D) (2 * n) := by
  induction n with
  | zero => simp [signBudget]
  | succ n ih =>
    unfold closeScales twoScales at *
    rw [pair_budget, pair_budget, ih, near_budget (hn n) (hd n)]
    ring

theorem sign_contrast_succ (N : ℕ → ℕ) (D : ℕ → ℝ) (n : ℕ) (μ ν : Population) :
    (oneSign N D).contrast (n + 1) μ ν =
      (oneSign N D).contrast n μ ν + N n * signContrast (D n) μ ν := by
  rw [Schedule.contrast_eq, Schedule.contrast_eq, Fin.sum_univ_castSucc]
  rfl

theorem pair_contrast (N : ℕ → ℕ) (a b : ℕ → ℝ) (n : ℕ) (μ ν : Population) :
    (oneSign (pairCounts N) (alternate a b)).contrast (2 * (n + 1)) μ ν =
      (oneSign (pairCounts N) (alternate a b)).contrast (2 * n) μ ν +
      (N n * signContrast (a n) μ ν + 4 * N n * signContrast (b n) μ ν) := by
  rw [Nat.mul_succ, sign_contrast_succ, sign_contrast_succ, add_assoc]
  simp only [pairCounts, alternate_even, alternate_odd, Nat.cast_mul, Nat.cast_ofNat]

end Rati.SLT.DiscountProbe.FreshPanel
