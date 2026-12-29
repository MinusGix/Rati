/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Occupation
import Rati.Learning.PathLimits

/-! # Subsequential limits of a weighted fraction

A fraction with bounded individual weights and diverging total
weight has vanishing jumps. If arbitrarily late fractions are close
to both endpoints then every intermediate frequency recurs.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w T Z : ℕ → ℝ} {p : ℕ → Prop} {i k n : ℕ} {x y z ε δ : ℝ}

theorem fraction_compl (hm : 0 < mass w k) (p : ℕ → Prop) :
    fraction w (fun n => ¬ p n) k = 1 - fraction w p k := by
  have he : mean w (fun _ => 1) k = 1 := by
    rw [mean, ← sum_mul, ← mass, mul_one, div_self hm.ne']
  rw [← he, fraction, fraction, ← mean_sub]
  congr 1
  funext n
  by_cases h : p n <;> simp [h]

theorem fraction_off (hw : ∀ n, 0 ≤ w n) (hik : i ≤ k)
    (hp : ∀ j ∈ Set.Ico i k, ¬p j) : fraction w p k ≤ mass w i / mass w k := by
  apply div_le_div_of_nonneg_right _ (mass_nonneg hw k)
  induction k, hik using Nat.le_induction with
  | base =>
    exact sum_le_sum fun j _ => mul_le_of_le_one_right (hw j) (by dsimp only; split <;> simp)
  | succ k hk ih =>
    simp only [sum_range_succ, hp k ⟨hk, Nat.lt_succ_self _⟩, ite_false, mul_zero, add_zero]
    exact ih fun j hj => hp j ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩

theorem fraction_step (hw : ∀ n, 0 ≤ w n) (hb : ∀ n, w n ≤ 1) (hm : 0 < mass w n)
    (p : ℕ → Prop) : fraction w p (n + 1) ≤ fraction w p n + 1 / mass w n := by
  unfold fraction mean
  rw [← add_div, sum_range_succ]
  apply div_le_div₀ _ _ hm
  · rw [mass_succ]
    exact le_add_of_nonneg_right (hw _)
  · exact add_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (by dsimp only; split <;> simp))
      zero_le_one
  exact add_le_add le_rfl ((mul_le_of_le_one_right (hw n) (by dsimp only; split <;> simp)).trans
    (hb n))

/-- Arbitrarily late visits near two values force all intermediate
values to recur if upward jumps are eventually small. -/
theorem cluster_of_upcrossings (hlow : ∀ t > y, ∃ᶠ n in atTop, Z n < t)
    (hhigh : ∀ t < z, ∃ᶠ n in atTop, t < Z n)
    (hstep : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, Z (n + 1) < Z n + ε)
    (hx : x ∈ Set.Icc y z) : MapClusterPt x atTop Z := by
  refine mapClusterPt_iff_frequently.mpr fun s hs => ?_
  obtain ⟨ε, he, hh⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hstep ε he)
  by_contra hn
  obtain ⟨M, hM⟩ := eventually_atTop.mp (not_frequently.mp hn)
  have gap (n : ℕ) (hn : M ≤ n) (hl : Z n < x + ε) :
      Z n ≤ x - ε := by
    by_contra! hu'
    apply hM n hn
    apply hh
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith only [hu', hl]
  obtain ⟨k, hk, hk'⟩ := ((hlow (x + ε) (by linarith only [he, hx.1])).and_eventually
    (eventually_ge_atTop (max M N))).exists
  obtain ⟨n, hn, hkn⟩ := ((hhigh (x - ε) (by linarith only [he, hx.2])).and_eventually
    (eventually_ge_atTop k)).exists
  apply hn.not_ge
  clear hn
  induction n, hkn using Nat.le_induction with
  | base => exact gap k ((le_max_left _ _).trans hk') hk
  | succ n hn ih =>
    have hn' := hk'.trans hn
    have ht := hN n ((le_max_right _ _).trans hn')
    apply gap _ ((le_max_left _ _).trans (hn'.trans (Nat.le_succ n)))
    linarith only [ih, ht, he]

theorem cluster_of_steps (hlow : MapClusterPt y atTop Z) (hhigh : MapClusterPt z atTop Z)
    (hstep : Tendsto (fun n => Z (n + 1) - Z n) atTop (𝓝 0))
    (hx : x ∈ Set.Icc y z) : MapClusterPt x atTop Z := by
  refine cluster_of_upcrossings (fun t ht =>
    mapClusterPt_iff_frequently.mp hlow _ (gt_mem_nhds ht))
    (fun t ht => mapClusterPt_iff_frequently.mp hhigh _ (lt_mem_nhds ht)) ?_ hx
  intro ε he
  filter_upwards [hstep.eventually (gt_mem_nhds he)] with n hn
  exact (sub_lt_iff_lt_add'.mp hn)

structure AllFrequencies (w : ℕ → ℝ) (p : ℕ → Prop) : Prop where
  weights : Weights w
  bounded : ∀ n, w n ≤ 1
  low : LowerLimit (fraction w p) 0
  high : UpperLimit (fraction w p) 1

namespace AllFrequencies

variable (h : AllFrequencies w p)
include h

theorem cluster (x : ℝ) : MapClusterPt x atTop (fraction w p) ↔ x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · intro hx
    obtain ⟨φ, _, he⟩ := hx.tendsto_subseq
    exact isClosed_Icc.mem_of_tendsto he (Eventually.of_forall fun n =>
      fraction_mem h.weights.nonneg _ (φ n))
  intro hx
  refine cluster_of_upcrossings h.low.frequent h.high.frequent ?_ hx
  intro ε he
  have hu := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h.weights.top).eventually
    (gt_mem_nhds he)
  filter_upwards [h.weights.positive, hu] with n hm hn
  exact (fraction_step h.weights.nonneg h.bounded hm p).trans_lt (by gcongr)

theorem not_tendsto (x : ℝ) : ¬Tendsto (fraction w p) atTop (𝓝 x) := by
  intro ht
  have h₀ := (h.cluster 0).mpr ⟨le_rfl, zero_le_one⟩
  have h₁ := (h.cluster 1).mpr ⟨zero_le_one, le_rfl⟩
  obtain ⟨φ, hφ, he⟩ := h₀.tendsto_subseq
  obtain ⟨ψ, hψ, hu⟩ := h₁.tendsto_subseq
  exact zero_ne_one ((tendsto_nhds_unique he (ht.comp hφ.tendsto_atTop)).trans
    (tendsto_nhds_unique (ht.comp hψ.tendsto_atTop) hu))

theorem frequent : ∃ᶠ n in atTop, p n := by
  by_contra hn
  apply h.not_tendsto 0
  apply h.weights.mean_zero
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [not_frequently.mp hn] with n hh
  simp only [hh, ite_false]

end AllFrequencies

end Rati.Learning.Occupation
