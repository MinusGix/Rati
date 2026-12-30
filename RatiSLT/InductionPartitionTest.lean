/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionGain

/-!
# A logical induction test for learning a partition

On any one path using boundedly many distinct labels, the excess
fitted gain above the cost of separate learning is unbounded exactly
when the learner's order stream is an exploit. Growing libraries have
an explicit error bar.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Coding

open Rati.LogicalInduction Forecast Forecast.Routing BitCost Real Finset

variable {x : Forecast.Path} {s : Router}

theorem log_test {f : Rule} (pos : ∀ w, 0 < capital coin f w) :
    Wins (capital coin f) x ↔ ∀ M : ℝ, ∃ n, M < earnings f (past x n) := by
  constructor
  · intro win M
    obtain ⟨N,h⟩ := exists_nat_gt (exp M)
    obtain ⟨n,hn⟩ := win N
    exact ⟨n, (Real.lt_log_iff_exp_lt (Rat.cast_pos.mpr (pos _))).mpr
      (h.trans (by exact_mod_cast hn))⟩
  · intro large M
    obtain ⟨n,h⟩ := large (log (max 1 (M:ℝ)))
    exact ⟨n,Rat.cast_lt (K := ℝ) |>.mp ((le_max_right _ _).trans_lt
      ((log_lt_log_iff (by positivity) (Rat.cast_pos.mpr (pos _))).mp h))⟩

def learner (s : Router) : Desk := place (invest coin (partition s))

theorem fast_learner (hs : Fast s) : Fast (learner s) :=
  fast_place (fast_invest fast_coin (fast_partition hs))

theorem test_exact {K : ℕ} (cap : ∀ n, (used s (past x n)).card ≤ K) :
    ExploitsStream (live x) payoff (fair x) (run (learner s) x) ↔
    ∀ M : ℝ, ∃ n, M < netFit s (past x n) := by
  rw [learner, trade_forecast (proper_partition s), log_test (pos_partition s)]
  have h (n : ℕ) := abs_le.mp ((partition_error s (past x n)).trans
    (Nat.cast_le (α := ℝ) |>.mpr (cap n)))
  constructor
  · intro win M
    obtain ⟨n, hn⟩ := win (M + K)
    exact ⟨n, by linarith [(h n).2]⟩
  · intro gain M
    obtain ⟨n, hn⟩ := gain (M + K)
    exact ⟨n, by linarith [(h n).1]⟩

theorem safe_bound (safe : Safe x) (hs : Fast s) :
    ∃ B : ℝ, ∀ n, let w := past x n
      fitted s w ≤ cost s w + (used s w).card + B := by
  have bound := safe_iff_prediction.mp safe _ (fast_partition hs) (proper_partition s)
  rw [log_test (pos_partition s)] at bound
  push Not at bound
  obtain ⟨B,h⟩ := bound
  refine ⟨B, fun n => ?_⟩
  dsimp only
  have e := (abs_le.mp (partition_error s (past x n))).1
  unfold netFit at e
  linarith [h n]

theorem bounded_of_cover {C : Finset ℕ} (cover : ∀ n, s (past x n) ∈ C) (n : ℕ) :
    (used s (past x n)).card ≤ C.card := by
  apply card_le_card
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  rw [past_length, mem_range] at hj
  rw [take_past x hj.le]
  exact cover j

/-- Learning from scratch every day has no predictive value. -/
theorem no_reuse : partition List.length = coin := by
  funext w
  have e : record List.length w.length w = [] := by
    unfold record
    rw [List.flatMap_eq_nil_iff]
    intro j hj
    have lt := List.mem_range.mp hj
    simp [min_eq_left lt.le, lt.ne]
  change kt (record List.length w.length w) = coin w
  rw [e]
  norm_num [kt, coin]

end Rati.SLT.Disclosure.Coding
