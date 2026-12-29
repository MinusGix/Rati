/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionBaseline

/-! # A scale-free obstruction from a hidden second moment

Normalize the difference of the two prices by their sum. The
one-sign ambiguity gives a lower bound in these units for
every design and every strictly positive price.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics
local instance : Nonempty Population := ⟨neutral⟩

def imbalance (c : ℝ) := |c-1| / (1+c)

theorem imbalance_mem (hc : 0 < c) : imbalance c ∈ Ico (0 : ℝ) 1 :=
  ⟨by unfold imbalance; positivity, (div_lt_one (by positivity : 0 < 1+c)).mpr (abs_gap_lt hc)⟩

theorem imbalance_mul (hc : 0 < c) : imbalance c * (1+c) = |c-1| :=
  div_mul_cancel₀ _ (by positivity : 1+c ≠ 0)

theorem balanced_of_small (hc : 0 < c) (h : imbalance c ≤ 1 / 3) :
    c ∈ Icc (1/2 : ℝ) 2 := by
  have hh := (div_le_iff₀ (by positivity : 0 < 1+c)).mp h
  constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2]

theorem baseline_imbalance (hc : 0 < c) :
    baseline c = (1+c) * (1-imbalance c) * (1+imbalance c) := by
  have he : (imbalance c * (1+c))^2 = (c-1)^2 := by rw [imbalance_mul hc, sq_abs]
  rw [baseline, div_eq_iff (by positivity : 1+c ≠ 0)]
  linarith only [he]

theorem residual_imbalance (hc : 0 < c) :
    residual c / baseline c = imbalance c / ((4-imbalance c)*(1+imbalance c)) := by
  have hn := imbalance_mem hc
  have hd : 0 < 4 - imbalance c := by linarith only [hn.2]
  have hu : 0 < 1 + imbalance c := by linarith only [hn.1]
  have he : mass c * (4-imbalance c) = 3 * imbalance c := by
    have h : mass c * (4 * (1+c) - |c-1|) = 3 * |c-1| :=
      div_mul_cancel₀ _ (denom_pos hc).ne'
    rw [← imbalance_mul hc] at h
    apply mul_right_cancel₀ (show 1+c ≠ 0 by positivity)
    linarith only [h]
  rw [div_eq_div_iff (baseline_pos hc).ne' (mul_pos hd hu).ne', residual,
    baseline_imbalance hc, ← imbalance_mul hc]
  linarith only [congrArg (fun x => x * imbalance c * (1+c) * (1+imbalance c)) he]

theorem relative_floor (hm : ∀ i, S.m i = 1) (n : ℕ) (hc : 0 < c) :
    imbalance c / 6 ≤ relative S n c := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (cost_floor hm n hc) (baseline_pos hc).le)
  rw [residual_imbalance hc]
  have hn := imbalance_mem hc
  refine div_le_div_of_nonneg_left hn.1 (mul_pos (by linarith only [hn.2])
    (by linarith only [hn.1])) ?_
  nlinarith only [hn.2, sq_nonneg (imbalance c - 1)]

theorem imbalance_zero_iff (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => imbalance (C n)) atTop (𝓝 0) ↔ Tendsto C atTop (𝓝 1) := by
  constructor
  · intro h
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun n => norm_nonneg _) ?_
      (show Tendsto (fun n => 3 * imbalance (C n)) atTop (𝓝 0) by
        simpa only [mul_zero] using h.const_mul 3)
    filter_upwards [hc, (tendsto_order.mp h).2 (1/3) (by norm_num)] with n hn he
    rw [Real.norm_eq_abs, ← imbalance_mul hn]
    linarith only [mul_le_mul_of_nonneg_left (balanced_of_small hn he.le).2 (imbalance_mem hn).1]
  intro h
  simpa [imbalance, Pi.div_def] using ((h.sub_const 1).abs.div (h.const_add 1) (by norm_num))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
