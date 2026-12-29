/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportCoin

/-!
# A necessary precision for a changing common question

Every successful design with a specified direction has a forced
ratio of the odd and even contrasts. For the sum of the first two
moments a grid of M intervals needs M times the attenuation
asymptotically at least one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N M : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {Q : ℕ → Question} {R : Rule (fun i => Fin (N i) → Y i) ℝ}

/-- The yes-probability on each input is a multiple of 1/m. -/
def Grid (m : ℕ) (q : Question) :=
  ∀ w, ∃ k : ℕ, (m : ℝ) * q w true = k

def Precise (M : ℕ → ℕ) (d : ℕ → ℝ) :=
  Tendsto (fun i => min (1 : ℝ) (M i * d i)) atTop (𝓝 1)

theorem combined_direction :
    (mixtures Signal).Direction combined (point high) (point low)
      (fun μ => combined μ / 2) := by
  refine ⟨fun μ ν t ht => ?_, ?_, ?_, ?_, fun μ ν h => ?_, continuous_combined⟩
  · simp only [combined, affine_moment 1 _ _ _ ht, affine_moment 2 _ _ _ ht]
    ring
  · norm_num [combined, point_moment, high]
  · norm_num [combined, point_moment, low]
  · norm_num [combined, point_moment, high, low]
  linarith

theorem changing_scalar (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (d : ℕ → ℝ) (Q : ℕ → Question) :
    ScalarObservation (mixtures Signal) (changing L d Q) (fun i μ => yes (Q i) (d i) μ true) :=
  scalar_replies (fun i => records 2 (d i)) (fun _ _ => continuous_record _ _ _) L Q

theorem endpoints (q : Question) (z : ℝ) :
    yes q z (point high) true - yes q z (point low) true = 2 * (linear q * tanh z) ∧
    yes q z (point zeroSignal) true - yes q z (point low) true =
      linear q * tanh z - quadratic q * tanh z ^ 2 := by
  simp only [probability, point_linked, high, low, zeroSignal, mul_one, mul_neg, mul_zero,
    tanh_neg, tanh_zero]
  constructor <;> ring

/-- The normalized reading at the neutral population fixes the relative
weight of the even term. This applies to every target with this direction. -/
theorem direction_ratio {D : Type*} [MetricSpace D] {F : Population → D} {v : Population → ℝ}
    {T : Rule (fun i => Fin (N i) → Y i) D}
    (hv : (mixtures Signal).Direction F (point high) (point low) v)
    (h : Consistent (changing L d Q) F T) :
    (∀ᶠ i in atTop, linear (Q i) * tanh (d i) ≠ 0) ∧
      Tendsto (fun i => quadratic (Q i) * tanh (d i) / linear (Q i)) atTop
        (𝓝 (1 - 2 * v (point zeroSignal))) := by
  have hs := changing_scalar L d Q
  have hm : ∀ᶠ i in atTop, linear (Q i) * tanh (d i) ≠ 0 := by
    filter_upwards [hs.distinct h hv.diff] with i hi
    have he := sub_ne_zero.mpr hi
    rw [(endpoints _ _).1] at he
    exact right_ne_zero_of_mul he
  have ht := hs.normalized h hv (point zeroSignal)
  refine ⟨hm, ?_⟩
  have hu := (ht.const_mul 2).const_sub 1
  apply hu.congr'
  filter_upwards [hm] with i hi
  rw [(endpoints _ _).1, (endpoints _ _).2]
  have ha := left_ne_zero_of_mul hi
  have hb := right_ne_zero_of_mul hi
  field_simp
  ring

/-- The even and odd terms have to balance, even for a question
whose entries move arbitrarily at each stage. -/
theorem forced_ratio (h : Consistent (changing L d Q) combined R) :
    (∀ᶠ i in atTop, linear (Q i) * tanh (d i) ≠ 0) ∧
      Tendsto (fun i => quadratic (Q i) * tanh (d i) / linear (Q i)) atTop (𝓝 1) := by
  simpa only [show combined (point zeroSignal) / 2 = 0 by
    norm_num [combined, point_moment, zeroSignal], mul_zero, sub_zero] using
    direction_ratio combined_direction h

theorem contrast_bound (q : Question) : |quadratic q| ≤ 1 / 2 := by
  rw [abs_le]
  unfold quadratic
  have hb (w) : q w true ∈ Icc (0 : ℝ) 1 := ⟨(q w).nonneg _, (q w).le_one _⟩
  simp only [mem_Icc] at hb
  constructor <;> linarith [hb ![true,true], hb ![true,false], hb ![false,true], hb ![false,false]]

theorem Grid.lower {m : ℕ} (hm : 0 < m) {q : Question} (h : Grid m q) (ha : linear q ≠ 0) :
    1 / 2 ≤ m * |linear q| := by
  obtain ⟨a, h₁⟩ := h ![true,true]
  obtain ⟨b, h₂⟩ := h ![false,false]
  have he : 2 * (m : ℝ) * linear q = a - (b : ℝ) := by
    rw [linear, ← h₁, ← h₂]; ring
  have hn : a ≠ b := by
    intro e
    rw [e, sub_self] at he
    exact ha ((mul_eq_zero.mp he).resolve_left (by positivity))
  have hh : (1 : ℝ) ≤ |(a : ℝ) - b| := by
    rcases lt_or_gt_of_ne hn with h' | h'
    · have ht : (a : ℝ) + 1 ≤ b := by exact_mod_cast h'
      exact le_trans (by linarith : (1 : ℝ) ≤ -(a - (b : ℝ))) (neg_le_abs _)
    have ht : (b : ℝ) + 1 ≤ a := by exact_mod_cast h'
    exact le_trans (by linarith : (1 : ℝ) ≤ a - (b : ℝ)) (le_abs_self _)
  rw [← he, abs_mul, abs_of_pos (by positivity : 0 < 2 * (m : ℝ))] at hh
  linarith

/-- An M-point uniform seed cannot realize normalized even weight
larger in magnitude than M times the mismatch, up to a vanishing error. -/
theorem grid_bound {b : ℝ} (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i)
    (hg : ∀ i, Grid (M i) (Q i)) (hn : ∀ᶠ i in atTop, linear (Q i) * tanh (d i) ≠ 0)
    (ht : Tendsto (fun i => quadratic (Q i) * tanh (d i) / linear (Q i)) atTop (𝓝 b)) :
    Tendsto (fun i => min |b| (M i * d i)) atTop (𝓝 |b|) := by
  have hu := ht.abs.min (tendsto_const_nhds (x := |b|))
  rw [min_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds ?_
    (.of_forall fun i => min_le_left _ _)
  filter_upwards [hn, hs.positive] with i hi hd
  change 0 < d i at hd
  have ha := left_ne_zero_of_mul hi
  apply le_min (min_le_right _ _)
  apply (min_le_left _ _).trans
  rw [abs_div, abs_mul, div_le_iff₀ (abs_pos.mpr ha), mul_right_comm]
  exact mul_le_mul ((contrast_bound _).trans ((hg i).lower (hm i) ha))
    ((tanh_abs_le _).trans (abs_of_pos hd).le) (abs_nonneg _) (by positivity)

theorem necessary_precision (hs : Vanishing (design N d)) (hm : ∀ i, 0 < M i)
    (hg : ∀ i, Grid (M i) (Q i)) (h : Consistent (changing L d Q) combined R) :
    Precise M d := by
  obtain ⟨hn, ht⟩ := forced_ratio h
  simpa only [Precise, abs_one] using grid_bound hs hm hg hn ht

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
