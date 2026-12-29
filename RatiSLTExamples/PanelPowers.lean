/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchIdentification
import RatiSLTExamples.Schedules

/-! # Population thresholds with polynomially many people

At stage n each of ceil(n^β) people supplies n actions, all with
mismatch n^(-α). The observable moments have a strict cutoff.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Experiments
open MeasureTheory.LevyProkhorov

variable {α β : ℝ} {k : ℕ}

def powers (α β : ℝ) : Schedule where
  m n := n
  N n := ⌈(n : ℝ) ^ β⌉₊
  d := decay α

theorem powers_vanish (ha : 0 < α) (β : ℝ) : Vanishing (powers α β) := by
  refine ⟨?_, (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change 0 < (n : ℝ) ^ (-α)
  positivity

theorem powers_length (α β : ℝ) : Tendsto (powers α β).m atTop atTop := tendsto_id

theorem powers_people (α : ℝ) (hb : 0 < β) : Tendsto (powers α β).N atTop atTop := by
  have ht := (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (b : ℝ))] with n hn
  exact_mod_cast (show (b : ℝ) ≤ ((powers α β).N n : ℝ) from hn.trans (Nat.le_ceil _))

theorem powers_budget (α : ℝ) (hb : 0 < β) (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let A := (n : ℝ) ^ (β + (1 - 2 * α) * k)
    let B := ((powers α β).N n : ℝ) * info n (decay α n) ^ k
    A ≤ B ∧ B ≤ 2 * A := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hh : info n (decay α n) = (n : ℝ) ^ (1 - 2 * α) :=
    (info_strength _ _).trans (strength_batch_decay α hn)
  have hl : 1 ≤ (n : ℝ) ^ β :=
    Real.one_le_rpow (by exact_mod_cast hn) hb.le
  dsimp only
  rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le, hh, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity),
    mul_le_mul_of_nonneg_right ((Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ β)).le.trans
      (by linarith)) (by positivity)⟩

theorem powers_enough (α : ℝ) (hb : 0 < β) (k : ℕ) :
    Enough (powers α β) k ↔ 0 < β + (1 - 2 * α) * k := by
  rw [enough_iff, and_iff_right (powers_people α hb)]
  constructor
  · intro ht
    by_contra! h
    obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      (ht.eventually (eventually_gt_atTop 2))).exists
    have hu := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hn : 1 ≤ (n : ℝ)) h
    exact hlarge.not_ge ((powers_budget α hb k hn).2.trans (by linarith))
  intro hp
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1] with n hn using (powers_budget α hb k hn).1

theorem powers_moment (ha : 0 < α) (hb : 0 < β) (hk : 0 < k) :
    (∃ R, Consistent (powers α β).experiments (moment k) R) ↔
      0 < β + (1 - 2 * α) * k := by
  rw [moment_iff (powers_vanish ha β) hk ((powers_length α β).eventually
    (eventually_ge_atTop k)), powers_enough α hb]

/-- Any positive polynomial rate of panel growth suffices through
the critical power. Above it, no fixed polynomial rate is enough
to recover the entire distribution. -/
theorem powers_population (ha : 0 < α) (hb : 0 < β) :
    Estimable (powers α β).experiments (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      α ≤ 1/2 := by
  rw [full_law_iff (powers_vanish ha β) (powers_length _ _)]
  constructor
  · intro h
    by_contra! he
    have hp : 0 < 2 * α - 1 := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (β / (2 * α - 1))
    have hn' : 0 < n := by exact_mod_cast (div_pos hb hp).trans hn
    have hh := (powers_enough α hb n).mp (h n hn')
    linarith [(div_lt_iff₀ hp).mp hn]
  intro h j _
  rw [powers_enough α hb]
  exact add_pos_of_pos_of_nonneg hb (mul_nonneg (by linarith) (Nat.cast_nonneg _))

/-- With n² people, n actions and mismatch 1/n, precisely the
continuous functions of mean signal are uniformly learnable. -/
theorem mean_only {D : Type*} [MetricSpace D] {F : Population → D} (hf : Continuous F) :
    Estimable (powers 1 2).experiments F ↔
      ∀ μ ν, moment 1 μ = moment 1 ν → F μ = F ν := by
  have he : Enough (powers 1 2) 1 := (powers_enough _ (by norm_num) _).mpr (by norm_num)
  have hn : ¬ Enough (powers 1 2) 2 := by rw [powers_enough _ (by norm_num)]; norm_num
  rw [estimable_iff (powers_vanish (by norm_num) _) (powers_length _ _) hf,
    determined_iff (fun j hj hj' => by rwa [show j = 1 by omega]) hn]
  constructor
  · intro h μ ν hh
    apply h
    intro j hj
    interval_cases j
    · rw [moment_zero, moment_zero]
    exact hh
  exact fun h μ ν hh => h μ ν (hh 1 (by decide))

theorem mean_without_second :
    Estimable (powers 1 2).experiments (moment 1) ∧
      ¬ ∃ R, Consistent (powers 1 2).experiments (moment 2) R := by
  refine ⟨(mean_only (continuous_moment 1)).mpr fun _ _ h => h, ?_⟩
  rw [powers_moment (by norm_num) (by norm_num) (by decide)]
  norm_num

end Rati.SLT.DiscountProbe.FreshPanel
