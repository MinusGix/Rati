/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AffinityTest

/-! # Accumulated independent experiments

At time n observe all the first n samples. The alphabets and laws
may vary. If every finite experiment has positive affinity then
two fixed parameters separate precisely when the sum of the
negative log affinities diverges.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set Real
open scoped Topology

variable {Θ : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}

abbrev History (A : ℕ → Type*) (n : ℕ) := (i : Fin n) → A i.val

def accumulated (P : Sequence Θ A) : Sequence Θ (History A) :=
  fun n x => ProbDist.pi fun i : Fin n => P i.val x

theorem affinity_pi {I : Type*} [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)] (p q : (i : I) → ProbDist (Y i) ℝ) :
    bhattacharyya (ProbDist.pi p) (ProbDist.pi q) = ∏ i, bhattacharyya (p i) (q i) := by
  unfold bhattacharyya
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ProbDist.pi_apply, ProbDist.pi_apply, ← Finset.prod_mul_distrib]
  exact sqrt_prod _ fun i _ => mul_nonneg ((p i).nonneg _) ((q i).nonneg _)

variable {x y : Θ}

theorem accumulated_affinity (hp : ∀ i, 0 < bhattacharyya (P i x) (P i y)) (n : ℕ) :
    bhattacharyya (accumulated P n x) (accumulated P n y) =
      exp (-(∑ i ∈ Finset.range n, -log (bhattacharyya (P i x) (P i y)))) := by
  unfold accumulated
  rw [affinity_pi, Finset.sum_neg_distrib, neg_neg, exp_sum,
    ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl fun i _ => (exp_log (hp i.val)).symm

theorem accumulated_separation_iff (hp : ∀ i, 0 < bhattacharyya (P i x) (P i y)) :
    Tendsto (fun n => 1 - tvDist (accumulated P n x) (accumulated P n y)) atTop (𝓝 0) ↔
      ¬ Summable (fun i => -log (bhattacharyya (P i x) (P i y))) := by
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => neg_nonneg.mpr (log_nonpos (hp i).le (bhattacharyya_le_one _ _)))]
  constructor
  · intro h
    have ht := h.sqrt.mul_const (√2)
    rw [sqrt_zero, zero_mul] at ht
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [ht.eventually (gt_mem_nhds (exp_pos (-b)))] with n hn
    have hh := (ProbDist.affinity_overlap _ _).trans_lt hn
    rw [accumulated_affinity hp, exp_lt_exp, neg_lt_neg_iff] at hh
    exact hh.le
  intro h
  refine squeeze_zero (fun n => sub_nonneg.mpr (tvDist_le_one _ _))
    (fun n => (ProbDist.overlap_le_affinity _ _).trans_eq (accumulated_affinity hp n)) ?_
  exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)

end Rati.Learning.Experiments
