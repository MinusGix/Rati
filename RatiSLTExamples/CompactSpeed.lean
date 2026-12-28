/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.JointPoint
import Rati.Learning.StreamDeadlines

/-!
# A compact parameter space including arbitrarily fast decay

Use r = exp(-b) for the speed coordinate. At r = 0 only the first
action depends on the signal. Every prefix law varies continuously
on the resulting closed rectangle. This also accounts for limits of
models with no finite upper bound on b.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.CompactSpeed

open Rati.Learning Classification SpeedBand BinaryEvidence Set Filter MeasureTheory

def space := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

def encodePair (p : ℝ × ℝ) := (p.1, Real.exp (-p.2))

def logits (w : ℝ × ℝ) (i : ℕ) := w.2 ^ Real.log (↑(i + 1) : ℝ) * w.1

abbrev law (w : ℝ × ℝ) := streamLaw (logits w)

def finite (w : ℝ × ℝ) := w.1 = 0 ∨ w.2 < Real.exp (-(1 / 2))

open Classical in
def reduce (w : ℝ × ℝ) := if finite w then ((0, 0) : ℝ × ℝ) else (w.1, -Real.log w.2)

def compatible (w : ℝ × ℝ) := {v ∈ space | reduce v = reduce w}

theorem compact_space : IsCompact space := isCompact_Icc.prod isCompact_Icc

variable {p w v : ℝ × ℝ}

theorem encode_mem (hp : admissiblePair p) : encodePair p ∈ space :=
  ⟨abs_le.mp hp.1, (Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp.2)⟩

theorem logits_path (hw : 0 < w.2) : logits w = path w.1 (-Real.log w.2) := by
  ext i
  rw [logits, path, decay, Real.rpow_def_of_pos hw, Real.rpow_def_of_pos (by positivity),
    neg_neg, mul_comm (Real.log w.2)]

theorem logits_encode (p : ℝ × ℝ) : logits (encodePair p) = path p.1 p.2 := by
  rw [logits_path (Real.exp_pos _)]
  simp [encodePair]

theorem law_encode (p : ℝ × ℝ) : law (encodePair p) = actions p := by
  rw [law, logits_encode]

theorem finite_encode (p : ℝ × ℝ) : finite (encodePair p) ↔ finiteEnergy p.1 p.2 := by
  simp [finite, encodePair, finiteEnergy]

theorem reduce_encode (p : ℝ × ℝ) : reduce (encodePair p) = representative p := by
  rw [reduce, finite_encode, representative]
  simp [encodePair]

theorem decode_mem (hw : w ∈ space) : reduce w ∈ domain := by
  rw [reduce]
  split_ifs with h
  · norm_num [domain]
  have he := le_of_not_gt (fun ht => h (Or.inr ht))
  have hp := (Real.exp_pos _).trans_le he
  refine ⟨hw.1, neg_nonneg.mpr (Real.log_nonpos hp.le hw.2.2), ?_⟩
  have ht := Real.log_le_log (Real.exp_pos _) he
  rw [Real.log_exp] at ht
  dsimp
  linarith

theorem active_eq (h : ¬ finite w) : encodePair (reduce w) = w := by
  have hp : 0 < w.2 := (Real.exp_pos _).trans_le (le_of_not_gt (fun ht => h (Or.inr ht)))
  simp [encodePair, reduce, h, Real.exp_log hp]

theorem finite_iff : finite w ↔ (reduce w).1 = 0 := by
  rw [reduce]
  split_ifs with h
  · exact iff_of_true h rfl
  exact iff_of_false h (fun he => h (Or.inl he))

theorem finite_summable (hw : w ∈ space) (hf : finite w) :
    Summable (fun i => logits w i ^ 2) := by
  rcases hw.2.1.eq_or_lt with hz | hp
  · rw [← summable_nat_add_iff 1]
    have he (i : ℕ) : logits w (i + 1) = 0 := by
      have ht : 1 < (↑(i + 1 + 1) : ℝ) := by norm_cast; omega
      rw [logits, ← hz, Real.zero_rpow (Real.log_pos ht).ne', zero_mul]
    simp [he]
  rw [logits_path hp, path_summable]
  rcases hf with hx | ht
  · exact Or.inl hx
  have hh := Real.log_lt_log hp ht
  rw [Real.log_exp] at hh
  exact Or.inr (by linarith)

theorem law_reduce (hw : w ∈ space) :
    ae (law w) = ae (actions (reduce w)) := by
  by_cases hf : finite w
  · have he : ae (law w) = ae (streamLaw 0) := same_null_events (by
      simpa only [Pi.zero_apply, zero_sub, neg_sq] using finite_summable hw hf)
    exact he.trans (finiteEnergy.fair (b := (reduce w).2) (Or.inl (finite_iff.mp hf))).symm
  rw [← law_encode, active_eq hf]

theorem compatible_ae (hw : w ∈ space) (hv : v ∈ compatible w) : ae (law v) = ae (law w) := by
  rw [law_reduce hv.1, law_reduce hw, hv.2]

theorem continuous_logits (i : ℕ) : Continuous (fun w => logits w i) :=
  ((Real.continuous_rpow_const (Real.log_nonneg (by norm_cast; omega :
    1 ≤ (↑(i + 1) : ℝ)))).comp continuous_snd).mul continuous_fst

theorem prefix_continuous : PrefixContinuous law := by
  intro n S
  simp only [law, stream_chance, ProbDist.chance, ProbDist.expect]
  refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ continuous_const
  exact (BinaryRegression.continuous_law a).comp (f := fun w (i : Fin n) => logits w i)
    (continuous_pi fun i => continuous_logits i)

end Rati.SLT.DiscountProbe.Ages.CompactSpeed
