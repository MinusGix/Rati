/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EpochError

/-! # Financing a sequence of log-uniform bets

The reciprocal stopping level is proportional to the crossing
rate when that rate is small. Its series also diverges if the
rates are large infinitely often.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}
open LogEpoch
variable {d x : ℝ} {Z : ℕ → ℝ}

namespace Epoch

private def K := 16 * LogTilt.mass * Real.exp 20 / 3

private theorem k_pos : 0 < K := by
  have := LogTilt.mass_pos
  unfold K
  positivity

def level (q : ℝ) := max 1 (Real.exp 20 + 1 + K / q)

theorem level_ge (q : ℝ) : 1 ≤ level q := le_max_left _ _

private theorem level_eq (hx : 0 < x) : level x = Real.exp 20 + 1 + K / x := by
  apply max_eq_right
  linarith only [Real.exp_pos 20, div_pos k_pos hx]

theorem level_lt (hd : 0 < d) (hz : 0 < z) :
    Real.exp 20 * (1 + 16 * LogTilt.mass * Real.exp (z ^ 2 / 2) /
      (z * (Real.log (hi d) - Real.log (lo d)))) < level (rate d z) := by
  rw [level_eq (rate_pos hd hz), span, K, rate, Real.exp_neg]
  apply lt_of_lt_of_eq (lt_add_one _)
  field_simp
  ring

theorem diverges {q : ℕ → ℝ} (hq : ∀ᶠ j in atTop, 0 < q j) (hs : ¬Summable q) :
    ¬Summable (fun j => (level (q j))⁻¹) := by
  intro h
  apply hs
  apply (h.mul_left (2 * K)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  have he := h.tendsto_atTop_zero.const_mul (Real.exp 20 + 1)
  rw [mul_zero] at he
  filter_upwards [hq, he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj hh
  have hp := zero_lt_one.trans_le (level_ge (q j))
  rw [← div_eq_mul_inv, div_lt_iff₀ hp] at hh
  rw [Real.norm_of_nonneg hj.le, ← div_eq_mul_inv, le_div_iff₀ hp]
  have hb : q j * level (q j) = q j * (Real.exp 20 + 1) + K := by
    rw [level_eq hj, mul_add, mul_div_cancel₀ _ hj.ne']
  linarith only [mul_lt_mul_of_pos_left hh hj, hb]

def fund (H : ProbePlan) (j : ℕ) :=
  (H.block (start j) (start (j + 1))).window 0 1 (lo (LogEpoch.width j)) (hi (LogEpoch.width j))

theorem idle {a : Row n} (h : H.clock n a ∉ Ico (start j) (start (j + 1))) :
    Inactive (fund H j) n a := by
  apply window_idle
  rw [block_pick, ite_eq_right]
  exact h

theorem separate (H : ProbePlan) : Separate (fund H) := by
  intro i j hij n a
  by_cases hi : H.clock n a ∈ Ico (start i) (start (i + 1))
  · right
    apply idle
    intro hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.2.not_ge ((start_strict.monotone (Nat.succ_le_of_lt h)).trans hj.1)
    exact hj.2.not_ge ((start_strict.monotone (Nat.succ_le_of_lt h)).trans hi.1)
  exact Or.inl (idle hi)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem recurrent (hx : Follows P H 0 X) (hz : ∀ᶠ j in atTop, 0 < Z j)
    (hs : ¬Summable fun j => rate (LogEpoch.width j) (Z j)) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop,
      (∃ n, level (rate (LogEpoch.width j) (Z j)) ≤ fund H j n (history X n ω)) ∨
      ∃ᶠ n in atTop, 1 / 2 < fund H j n (history X n ω) := by
  refine stop_recurrence (D := H.law 0) (L := fun j => level (rate (LogEpoch.width j) (Z j)))
    hx (H.coherent 0) H.fairTree (separate H) ?_ (fun _ => level_ge _)
    (diverges (hz.mono fun j hj => rate_pos (width_pos j) hj) hs)
  filter_upwards with j
  exact ⟨window_capital _ _ (lo_pos _) (lo_lt (width_pos j)),
    window_entry _ _ _ (lo_pos _) (lo_lt (width_pos j))⟩

end Epoch

end Rati.SLT.DiscountProbe.ProbePlan
