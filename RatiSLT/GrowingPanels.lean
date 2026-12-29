/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LastPanel

/-! # Schedules where the last panel overwhelms the past

The number of people can be chosen recursively to make the
noise scale arbitrarily small compared with an ambiguity that
even an infinitely large new panel cannot resolve.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}

theorem census_rec (P : ℕ → ℕ → ℕ → Prop) (h : ∀ n k, ∃ c, P n k c) :
    ∃ N : ℕ → ℕ, ∀ n, P n (census N n) (N n) := by
  choose count hc using h
  let total : ℕ → ℕ := Nat.rec 0 fun n k => k + count n k
  let N (i) := count i (total i)
  have he (i) : census N i = total i := by
    induction i with
    | zero => simp [census, total]
    | succ i ih =>
      rw [census_succ, ih]
  exact ⟨N, fun n => by rw [he]; exact hc n _⟩

theorem signBudget_succ (N : ℕ → ℕ) (D : ℕ → ℝ) (i : ℕ) :
    signBudget N D (i+1) = signBudget N D i + N i * D i ^ 2 := by
  rw [signBudget, Fin.sum_univ_castSucc]
  simp only [signBudget, Fin.val_castSucc, Fin.val_last]

theorem signBudget_diverges (h : ∀ n : ℕ, (n : ℝ)+1 ≤ (N n : ℝ) * D n ^ 2) :
    Tendsto (signBudget N D) atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro n
  induction n with
  | zero => simp [signBudget]
  | succ n =>
    rw [signBudget_succ, Nat.cast_succ]
    exact (h n).trans (le_add_of_nonneg_left (signBudget_nonneg _ _ _))

theorem noiseScale_mul_lt {a b B : ℝ} (hb : 0 < b) (h : (a / b) ^ 2 ≤ B) :
    a * noiseScale B < b := by
  have hh : 0 < 1+B := by linarith only [h, sq_nonneg (a / b)]
  have hs : a / b < √(1+B) := by
    nlinarith only [h, sq_sqrt hh.le, sqrt_nonneg (1+B)]
  rw [noiseScale, ← div_eq_mul_inv, div_lt_iff₀ (sqrt_pos.mpr hh), mul_comm]
  exact (div_lt_iff₀ hb).mp hs

theorem exists_dominant_panels (hp : ∀ i, 0 < D i) (L : ℕ → ℝ) :
    ∃ N : ℕ → ℕ, (∀ n, census N n < N n) ∧ Tendsto (signBudget N D) atTop atTop ∧
      ∀ n, 256 * (|L n| + 1) * signScale N D (n+1) <
        noiseScale (2 * census N n) * responseGap (D n) := by
  let need (n k : ℕ) := (256 * (|L n| + 1) /
    (noiseScale (2*k) * responseGap (D n))) ^ 2
  have h (n k : ℕ) : ∃ m : ℕ, k < m ∧ (n : ℝ)+1 ≤ (m : ℝ) * D n ^ 2 ∧
      need n k ≤ (m : ℝ) * D n ^ 2 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max (k : ℝ) (max ((n : ℝ)+1) (need n k) / D n ^ 2))
    have he := (div_lt_iff₀ (pow_pos (hp n) 2)).mp (max_lt_iff.mp hm).2
    exact ⟨m, by exact_mod_cast (max_lt_iff.mp hm).1, max_le_iff.mp he.le⟩
  obtain ⟨N, hn⟩ := census_rec _ h
  refine ⟨N, fun n => (hn n).1, signBudget_diverges (fun n => (hn n).2.1), fun n => ?_⟩
  apply noiseScale_mul_lt (mul_pos (noiseScale_pos (by positivity)) (responseGap_pos (hp n)))
  rw [signBudget_succ]
  exact (hn n).2.2.trans (le_add_of_nonneg_left (signBudget_nonneg _ _ _))

theorem census_positive (h : ∀ n, census N n < N n) (i : ℕ) : 0 < N i :=
  lt_of_le_of_lt (Nat.zero_le _) (h i)

theorem census_increasing (h : ∀ n, census N n < N n) : StrictMono N := by
  refine strictMono_nat_of_lt_succ fun i => lt_of_le_of_lt ?_ (h (i+1))
  rw [census_succ]
  exact Nat.le_add_left _ _

end Rati.SLT.DiscountProbe.FreshPanel
