/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderLog
import Rati.Condensation.ShellWindow
import Rati.Condensation.BlockGap
import Rati.Condensation.ParityBlockLink

/-!
# A positive logarithmic surcharge at every length

Combine the asymptotic lower bound with the finite gap that
survives all information-preserving refinements.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Shell Experiment

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S}
    {D Y : Type} [Fintype S] [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

def gap (n : ℕ) := retained (square p) read * (blockValue (square p) read n - n * binaryRate p.p)

theorem gap_pos (l : 0 < n) : 0 < gap p n := by
  rw [gap,← rate_eq]
  exact mul_pos (retained_pos _ _ (imperfect p)) (sub_pos.mpr (block_strict _ _ (imperfect p) l))

omit [Fintype S] in
theorem gap_bound (h : ν.Push ((square p).iid n) z) (l : 0 < n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) (s : F → S) :
    n * binaryRate p.p + gap p n ≤ objective ν y s := by
  rw [gap,← rate_eq]
  exact (word_refinement_gap _ _ (imperfect p) l h f g).trans
    ((best_le (x := y) ν.push_id (raw_decodes y s)).trans_eq (raw_worst ν y s))

private theorem initial (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, 0 < n → n ≤ N → c * logSize n ≤ gap p n := by
  induction N with
  | zero => exact ⟨1,zero_lt_one,by intros; omega⟩
  | succ N ih =>
    obtain ⟨c,u,y⟩ := ih
    have e := Nat.succ_pos N
    have t := zero_lt_one.trans_le (logSize_one e)
    refine ⟨min c (gap p (N+1) / logSize (N+1)),lt_min u (div_pos (gap_pos p e) t),?_⟩
    intro n j k
    rcases k.eq_or_lt with rfl|l
    · exact (le_div_iff₀ t).mp (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (zero_le_one.trans
      (logSize_one j))).trans (y n j (by omega))

theorem log_from_gap {a : ℝ} (v : 0 < a) (b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c * logSize n ≤
      max (gap p n) (a * (log n - b)) := by
  obtain ⟨N,y⟩ := exists_nat_gt (exp (1 + 2 * b))
  obtain ⟨c,u,h⟩ := initial p N
  refine ⟨min c (a / 2),lt_min u (half_pos v),fun n l => ?_⟩
  have k := zero_le_one.trans (logSize_one l)
  rcases le_total n N with b|b
  · exact le_max_of_le_left ((mul_le_mul_of_nonneg_right (min_le_left _ _) k).trans (h n l b))
  have m := (lt_log_iff_exp_lt (Nat.cast_pos.mpr l)).mpr (y.trans_le (Nat.cast_le.mpr b))
  refine le_max_of_le_right ((mul_le_mul_of_nonneg_right (min_le_right _ _) k).trans ?_)
  unfold logSize
  linarith only [mul_lt_mul_of_pos_left m v]

theorem log_constant :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c * logSize n ≤
      max (gap p n) (logSlope p * (log n - 2 * logLoss p)) :=
  log_from_gap p (logSlope_pos p) _

end Rati.Condensation.NoisyParity.Words.Order
