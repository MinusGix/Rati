/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeightedBlocks
import Rati.Learning.QuerySchedule

/-! # Recurrent targets with vanishing increments

Use the running fraction of affirmative answers in a schedule with
long constant blocks. A vanishing regularization puts every target
strictly inside the interval while preserving all limit points.
-/

noncomputable section
namespace Rati.Learning.Occupation
open MeasureTheory Filter Set Tube
open scoped ENNReal Topology

variable {w : ℕ → ℝ}

theorem fraction_change (hw : Weights w) (hb : ∀ i, w i ≤ 1) (p : ℕ → Prop) :
    Tendsto (fun n => fraction w p (n + 1) - fraction w p n) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hw.top)
  filter_upwards [hw.positive] with n hn
  have hm : 0 < mass w (n + 1) := by
    rw [mass_succ]
    exact add_pos_of_pos_of_nonneg hn (hw.nonneg _)
  have hu := fraction_step hw.nonneg hb hn p
  have hl := fraction_step hw.nonneg hb hn (fun i => ¬p i)
  rw [fraction_compl hm, fraction_compl hn] at hl
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hu, hl]

theorem recurring_fraction {S : ℕ → Bool} (h : DominantBlocks S) :
    AllFrequencies count (fun i => S i = true) := by
  have he (b : Bool) (δ : ℝ) (hd : 0 < δ) (N : ℕ) :
      ∃ n ≥ N, 0 < mass count n ∧ fraction count (fun i => S i ≠ b) n < δ := by
    obtain ⟨a, n, ha, hn, hm, hs⟩ := h b δ hd N
    have hp : 0 < mass count n := by rw [mass_count]; exact_mod_cast Nat.zero_lt_of_lt hn
    refine ⟨n, ha.trans hn.le, hp,
      (fraction_off count_weights.nonneg hn.le (fun i hi => not_not.mpr (hs i hi))).trans_lt ?_⟩
    rw [div_lt_iff₀ hp, mass_count, mass_count]
    exact hm
  refine ⟨count_weights, fun _ => le_rfl, ⟨fun _ ha => Eventually.of_forall fun _ =>
    ha.trans_le (fraction_mem count_weights.nonneg _ _).1, ?_⟩, ⟨fun _ ha =>
    Eventually.of_forall fun _ => (fraction_mem count_weights.nonneg _ _).2.trans_lt ha, ?_⟩⟩
  · intro δ hd
    refine frequently_atTop.mpr fun N => ?_
    obtain ⟨n, hn, _, hl⟩ := he false δ hd N
    exact ⟨n, hn, by simpa only [Bool.not_eq_false] using hl⟩
  intro δ hd
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨n, hn, hp, hl⟩ := he true _ (sub_pos.mpr hd) N
  have hh := fraction_compl hp (fun i => S i = true)
  exact ⟨n, hn, by rw [hh] at hl; linarith only [hl]⟩

theorem slow_targets :
    ∃ p : ℕ → ℝ, (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, MapClusterPt t atTop p) ∧
      Tendsto (fun i => p (i + 1) - p i) atTop (𝓝 0) := by
  obtain ⟨S, hs⟩ := DominantBlocks.exists_schedule Bool
  let q := fraction count (fun i => S i = true)
  let s := fun i : ℕ => (1 : ℝ) / (i + 1)
  let p i := (q i + s i) / (1 + 2 * s i)
  have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu (i : ℕ) : q i ∈ Icc (0 : ℝ) 1 := fraction_mem count_weights.nonneg _ _
  have hp (i : ℕ) : 0 < s i := by unfold s; positivity
  have hn (i : ℕ) : 0 < 1 + 2 * s i := by have := hp i; positivity
  have hh : Tendsto (fun i => p i - q i) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) ht
    rw [Real.norm_eq_abs, abs_le]
    unfold p
    have hi := hp i
    have hj := hu i
    obtain ⟨h₁, h₂⟩ := hj
    rw [le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ (hn i), div_le_iff₀ (hn i)]
    constructor <;>
      nlinarith only [mul_le_of_le_one_left hi.le h₂, mul_nonneg hi.le h₁, sq_nonneg (s i)]
  refine ⟨p, fun i => ?_, fun t h => ?_, ?_⟩
  · exact ⟨div_pos (add_pos_of_nonneg_of_pos (hu i).1 (hp i)) (hn i),
      (div_lt_one (hn i)).mpr (by linarith only [(hu i).2, hp i])⟩
  · obtain ⟨φ, hφ, he⟩ := (((recurring_fraction hs).cluster t).mpr h).tendsto_subseq
    have hq : Tendsto (q ∘ φ) atTop (𝓝 t) := he
    have hv := (hh.comp hφ.tendsto_atTop).add hq
    rw [zero_add] at hv
    exact MapClusterPt.of_comp hφ.tendsto_atTop
      (hv.congr (f₂ := p ∘ φ) (fun _ => sub_add_cancel _ _)).mapClusterPt
  have he : Tendsto (fun i => q (i + 1) - q i) atTop (𝓝 0) :=
    fraction_change count_weights (fun _ => le_rfl) _
  have hv := ((hh.comp (tendsto_add_atTop_nat 1)).add he).sub hh
  rw [zero_add, sub_zero] at hv
  exact hv.congr fun i => by dsimp only [Function.comp_apply]; ring

end Rati.Learning.Occupation
