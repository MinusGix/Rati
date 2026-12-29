/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionSettlement

/-!
# Exact value of a Bayesian disclosure market

Let z n be the marginal likelihood of n successes. The next success
has price z (n+1) / z n. Selling is permitted. Among all portfolios
of fresh shares with a common loss bound of one, reinvesting the whole
account maximizes surviving capital at every horizon simultaneously.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter
open scoped Topology

structure Evidence (z : Pay) : Prop where
  pos : ∀ n, 0 < z n
  step : ∀ n, z (n+1) ≤ z n

def missing (z : Pay) : Pay := fun n => 1 - z (n+1) / z n

def reinvest (z : Pay) : Pay := fun n => z 0 / z (n+1)

namespace Evidence

variable {z q : Pay} (h : Evidence z)
include h

theorem nonneg (n : ℕ) : 0 ≤ missing z n :=
  sub_nonneg.mpr ((div_le_one (h.pos n)).mpr (h.step n))

theorem lt_one (n : ℕ) : missing z n < 1 :=
  sub_lt_self _ (div_pos (h.pos _) (h.pos _))

/-- The ceiling follows from the mark on false before each settlement. -/
theorem ceiling {B : ℝ}
    (floor : ∀ i, -B ≤ profit (missing z) q (i + 1) - q i) (n : ℕ) :
    (B + profit (missing z) q n) * z n ≤ B * z 0 := by
  induction n with
  | zero => simp [profit]
  | succ n ih =>
    have l : q n ≤ B + profit (missing z) q (n+1) := by linarith [floor n]
    have b := mul_le_mul_of_nonneg_right l (sub_nonneg.mpr (h.step n))
    have e : (profit (missing z) q (n+1) - profit (missing z) q n) * z n =
        q n * (z n - z (n+1)) := by
      rw [profit_succ, add_sub_cancel_left, missing]
      have := (h.pos n).ne'
      field_simp
    linarith

theorem best (n : ℕ) : 1 + profit (missing z) (reinvest z) n = z 0 / z n := by
  induction n with
  | zero => simp [profit, (h.pos 0).ne']
  | succ n ih =>
    rw [profit_succ, ← add_assoc, ih, reinvest, missing]
    have h1 := (h.pos n).ne'
    have h2 := (h.pos (n+1)).ne'
    field_simp
    ring

theorem best_funded (n : ℕ) :
    -1 ≤ profit (missing z) (reinvest z) (n+1) ∧
    -1 ≤ profit (missing z) (reinvest z) (n+1) - reinvest z n := by
  have a := h.best (n+1)
  have b := div_pos (h.pos 0) (h.pos (n+1))
  unfold reinvest at *
  constructor <;> linarith

theorem optimum (n : ℕ) :
    IsGreatest {v : ℝ | ∃ q, (∀ i, -1 ≤ profit (missing z) q (i + 1) ∧
      -1 ≤ profit (missing z) q (i + 1) - q i) ∧ v = 1 + profit (missing z) q n}
      (z 0 / z n) := by
  refine ⟨⟨_, h.best_funded, (h.best n).symm⟩, ?_⟩
  rintro _ ⟨q, floor, rfl⟩
  rw [le_div_iff₀ (h.pos n)]
  simpa using h.ceiling (B := 1) (q := q) (fun i => (floor i).2) n

/-- A lower bound on marginal likelihood characterizes finite total
discount. It may be checked on the limit when known. -/
theorem finite_iff : Summable (missing z) ↔ ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ z n := by
  constructor
  · intro hs
    obtain ⟨K, hK⟩ := funded_bound h.nonneg hs (funded_iff.mpr ⟨1, h.best_funded⟩)
    have hk : 0 ≤ K := by simpa [profit] using hK 0
    refine ⟨z 0 / (1+K), div_pos (h.pos 0) (by linarith), fun n => ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < 1 + K), mul_comm]
    exact (div_le_iff₀ (h.pos n)).mp (by rw [← h.best]; linarith [hK n])
  · rintro ⟨a, ha, hlo⟩
    by_contra hn
    obtain ⟨n, hu⟩ := (buy_settled h.nonneg hn).2 (z 0/a)
    have floor (i : ℕ) : -(1:ℝ) ≤ profit (missing z) (fun _ => 1) (i + 1) - 1 := by
      have g : 0 ≤ profit (missing z) (fun _ => 1) (i + 1) :=
        Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one (h.nonneg j)
      linarith
    have hi := (le_div_iff₀ (h.pos n)).mpr
      (show (1 + profit (missing z) (fun _ => 1) n) * z n ≤ z 0 by
        simpa using h.ceiling (q := fun _ => 1) (B := 1) floor n)
    linarith [div_le_div_of_nonneg_left (h.pos 0).le ha (hlo n)]

end Evidence

end Rati.SLT.Disclosure
