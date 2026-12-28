/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionBounds
import Rati.Learning.WeakMean

/-! # Stability of the least attainable selected mean

The variational equation avoids passing to the limit through a
discontinuous selection rule. Ties need not have probability zero.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W U V : Ω → ℝ} {x y w v : ℝ}

theorem residual_abs (hw : w ∈ Icc (0 : ℝ) 1) (x v : ℝ) :
    |residual x w v| ≤ |v - x| := by
  have h := cutoff_mem hw.2 x v
  rw [residual_eq hw.2, abs_mul, abs_of_nonneg (hw.1.trans h.1)]
  exact mul_le_of_le_one_right (abs_nonneg _) h.2

theorem Problem.mono (h : Problem P W V) (h' : Problem P U V) (hwu : ∀ ω, W ω ≤ U ω) :
    minimum P W V ≤ minimum P U V := by
  rw [← h'.optimal_eq]
  refine h.lower (h'.measurable_cutoff _) ?_
  exact fun ω => Icc_subset_Icc_left (hwu ω) (cutoff_mem (h'.floor_mem ω).2 _ _)

theorem Problem.strict_mono (h : Problem P W V) (h' : Problem P U V)
    (hwu : ∀ ω, W ω < U ω) (hv : ¬ ∀ᵐ ω ∂P, V ω ≤ minimum P W V) :
    minimum P W V < minimum P U V := by
  refine lt_of_le_of_ne (h.mono h' fun ω => (hwu ω).le) fun he => hv ?_
  have hw (ω) : optimal P U V ω ∈ Icc (W ω) 1 :=
    Icc_subset_Icc_left (hwu ω).le (cutoff_mem (h'.floor_mem ω).2 _ _)
  have heq := (h.optimal_iff (h'.measurable_cutoff _) hw).mp (h'.optimal_eq.trans he.symm)
  filter_upwards [heq] with ω hf
  by_contra! hn
  have hi : optimal P U V ω = optimal P W V ω := hf hn.ne'
  have hu : U ω ≤ optimal P U V ω := (cutoff_mem (h'.floor_mem ω).2 _ _).1
  rw [hi, optimal, cutoff, ite_eq_right hn.not_ge] at hu
  exact (hwu ω).not_ge hu

theorem Problem.bound (h : Problem P W V) (hv : ∀ ω, x ≤ V ω) :
    x ≤ minimum P W V := by
  rw [← h.optimal_eq]
  have hs := h.at_cutoff (minimum P W V)
  unfold optimal weightedMean
  rw [le_div_iff₀ hs.pos, ← integral_const_mul]
  refine integral_mono (hs.weight.const_mul _) hs.report fun ω => ?_
  exact mul_le_mul_of_nonneg_right (hv ω)
    ((h.floor_mem ω).1.le.trans (cutoff_mem (h.floor_mem ω).2 _ _).1)

variable {ι : Type*} {L : Filter ι}
  {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {Q : (i : ι) → Measure (Ω' i)}
  [∀ i, IsProbabilityMeasure (Q i)] {A B : (i : ι) → Ω' i → ℝ} {C : ℝ}

theorem minimum_limit (h : Problem P W V) (hs : ∀ᶠ i in L, Problem (Q i) (A i) (B i))
    (ht : ∀ x, Tendsto (fun i => balance (Q i) (A i) (B i) x) L (𝓝 (balance P W V x))) :
    Tendsto (fun i => minimum (Q i) (A i) (B i)) L (𝓝 (minimum P W V)) := by
  refine tendsto_order.mpr ⟨fun x hx => ?_, fun y hy => ?_⟩
  · filter_upwards [hs, (ht x).eventually (lt_mem_nhds (h.lt_minimum.mp hx))] with i hi hi'
    exact hi.lt_minimum.mpr hi'
  filter_upwards [hs, (ht y).eventually (gt_mem_nhds (h.minimum_lt.mp hy))] with i hi hi'
  exact hi.minimum_lt.mpr hi'

theorem balance_limit [L.NeBot]
    (hd : TendstoInDistribution (fun i ω => (A i ω, B i ω)) L (fun ω => (W ω, V ω)) Q P)
    (ha : ∀ᶠ i in L, ∀ ω, A i ω ∈ Icc (0 : ℝ) 1)
    (hc : 0 ≤ C) (hb : ∀ᶠ i in L, Integrable (fun ω => (B i ω) ^ 2) (Q i) ∧
      (∫ ω, (B i ω) ^ 2 ∂Q i) ≤ C) (x : ℝ) :
    Tendsto (fun i => balance (Q i) (A i) (B i) x) L (𝓝 (balance P W V x)) := by
  have hh : Continuous (fun z : ℝ × ℝ => residual x z.1 z.2) := by
    unfold residual
    fun_prop
  refine (weak_mean_sq (hd.continuous_comp hh)
    (show 0 ≤ 2 * (C + x ^ 2) by positivity) ?_).2
  filter_upwards [ha, hb] with i hai hbi
  have hi : Integrable (fun ω => 2 * ((B i ω) ^ 2 + x ^ 2)) (Q i) :=
    (hbi.1.add (integrable_const _)).const_mul _
  have hu (ω) : residual x (A i ω) (B i ω) ^ 2 ≤ 2 * ((B i ω) ^ 2 + x ^ 2) :=
    (sq_le_sq.mpr (residual_abs (hai ω) _ _)).trans (by nlinarith only [sq_nonneg (B i ω + x)])
  have hm := (hd.continuous_comp hh).forall_aemeasurable i
  have hp := hi.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hu ω)
  refine ⟨hp, (integral_mono hp hi hu).trans ?_⟩
  rw [integral_const_mul, integral_add hbi.1 (integrable_const _), integral_const,
    probReal_univ, one_smul]
  linarith only [hbi.2]

end Rati.Learning.Selection
