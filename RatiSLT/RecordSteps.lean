/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordMoments

/-! # Extracting multipliers from late actions

For a nonadaptive sequence of binary experiments the conditional mean
of each sign is fixed before seeing the earlier signs. If a signed
density integrates to zero against every prefix, multiplying it by a
late sign mean still integrates to zero against every earlier prefix.
The same is true of limits of suitable rescaled differences.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}
variable {h f : W → ℝ}
variable {m q : ℕ → W → ℝ} {B : ℝ}

/-- The next conditional sign mean is independent of the realized
prefix. The mass identities still make sense for impossible prefixes. -/
structure FixedMeans (m : ℕ → W → ℝ) : Prop where
  measurable : ∀ n, Measurable (m n)
  bound : ∀ n w, ‖m n w‖ ≤ 1
  coherent : ∀ w, Coherent (fun n a => (M.rows n).law w a)
  difference : ∀ n (a : Row n) w,
    m n w * (M.rows n).law w a =
      (M.rows (n + 1)).law w (follow a true) - (M.rows (n + 1)).law w (follow a false)

variable {M}

omit [IsProbabilityMeasure ν] in
theorem FixedMeans.earlier (hm : M.FixedMeans m) (hi : Integrable h ν)
    {k : ℕ} (hle : k ≤ n)
    (ha : ∀ a : Row n, (∫ w, h w * (M.rows n).law w a ∂ν) = 0) (a : Row k) :
    (∫ w, h w * (M.rows k).law w a ∂ν) = 0 := by
  induction n, hle using Nat.le_induction with
  | base => exact ha a
  | succ n _ ih =>
    apply ih
    intro b
    have he (w : W) : (M.rows n).law w b =
        (M.rows (n + 1)).law w (follow b true) + (M.rows (n + 1)).law w (follow b false) :=
      ((hm.coherent w).split n b).symm
    simp_rw [he, mul_add]
    rw [integral_add (M.integrable_weight hi (follow b true))
      (M.integrable_weight hi (follow b false)), ha, ha, add_zero]

omit [IsProbabilityMeasure ν] in
theorem FixedMeans.late (hm : M.FixedMeans m) (hh : M.ZeroMoments ν h)
    {k : ℕ} (hle : k ≤ n) (a : Row k) :
    (∫ w, h w * m n w * (M.rows k).law w a ∂ν) = 0 := by
  refine hm.earlier
    (hh.integrable.mul_bdd (hm.measurable n).aestronglyMeasurable (.of_forall (hm.bound n)))
    hle (fun b => ?_) a
  simp_rw [mul_assoc, hm.difference, mul_sub]
  rw [integral_sub (M.integrable_weight hh.integrable (follow b true))
    (M.integrable_weight hh.integrable (follow b false)), hh.zero, hh.zero, sub_zero]

omit [IsProbabilityMeasure ν] in
theorem FixedMeans.late_residual (hm : M.FixedMeans m) (hh : M.ZeroMoments ν h)
    (hf : M.Multiplier ν f) (c : ℝ) {k : ℕ} (hle : k ≤ n) (a : Row k) :
    (∫ w, h w * (M.rows k).law w a * ((m n w - f w) / c) ∂ν) = 0 := by
  have hi := hh.integrable.mul_bdd (hm.measurable n).aestronglyMeasurable
    (.of_forall (hm.bound n))
  have he (w : W) : h w * (M.rows k).law w a * ((m n w - f w) / c) =
      (h w * m n w * (M.rows k).law w a - h w * f w * (M.rows k).law w a) / c := by ring
  simp_rw [he]
  rw [integral_div, integral_sub (M.integrable_weight hi a)
    (M.integrable_weight (hf hh).integrable a), hm.late hh hle, (hf hh).zero, sub_zero, zero_div]

omit [IsProbabilityMeasure ν] in
/-- A bounded rescaling of a late test can converge to a useful
multiplier even when the unscaled test becomes completely uninformative. -/
theorem FixedMeans.multiplier (hm : M.FixedMeans m)
    (hq : ∀ n, M.Multiplier ν (q n)) (hqm : ∀ n, Measurable (q n))
    {d : ℕ → ℝ} (hf : Measurable f)
    (hb : ∀ n, ∀ᵐ w ∂ν, ‖(m n w - q n w) / d n‖ ≤ B)
    (hl : ∀ᵐ w ∂ν, Tendsto (fun n => (m n w - q n w) / d n) atTop (𝓝 (f w))) :
    M.Multiplier ν f := by
  intro h hh
  have hfb : ∀ᵐ w ∂ν, ‖f w‖ ≤ B := by
    filter_upwards [hl, ae_all_iff.mpr hb] with w hw hw'
    exact le_of_tendsto hw.norm (.of_forall hw')
  refine ⟨hh.integrable.mul_bdd hf.aestronglyMeasurable hfb, fun k a => ?_⟩
  let v (w : W) := h w * (M.rows k).law w a
  let r (n : ℕ) (w : W) := (m n w - q n w) / d n
  have hi : Integrable v ν := M.integrable_weight hh.integrable a
  have ht : Tendsto (fun n => ∫ w, v w * r n w ∂ν) atTop (𝓝 (∫ w, v w * f w ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => ‖v w‖ * B) ?_
      (hi.norm.mul_const _) ?_ ?_
    · intro n
      exact hi.aestronglyMeasurable.mul
        (((hm.measurable n).sub (hqm n)).div_const _).aestronglyMeasurable
    · intro n
      filter_upwards [hb n] with w hw
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    · filter_upwards [hl] with w hw
      exact hw.const_mul _
  have hz : Tendsto (fun n => ∫ w, v w * r n w ∂ν) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (hm.late_residual hh (hq n) (d n) hn a).symm
  simp_rw [mul_right_comm (h _) (f _)]
  exact tendsto_nhds_unique ht hz

omit [IsProbabilityMeasure ν] in
theorem Multiplier.const (M : HistoryModel W) (ν : Measure W) (c : ℝ) :
    M.Multiplier ν (fun _ => c) := fun _ hh => hh.scale c

omit [IsProbabilityMeasure ν] in
theorem Multiplier.scale (hf : M.Multiplier ν f) (c : ℝ) :
    M.Multiplier ν (fun w => f w * c) := by
  intro h hh
  simp only [← mul_assoc]
  exact (hf hh).scale c

omit [IsProbabilityMeasure ν] in
/-- Induction on the order of a sign-mean expansion. Each coefficient
is a multiplier if the preceding coefficients are multipliers and the
normalized remainder converges with a common bound. -/
theorem FixedMeans.coefficient (hm : M.FixedMeans m) {d : ℕ → ℝ} {c : ℕ → W → ℝ}
    {k : ℕ} (hc : ∀ j ≤ k, Measurable (c j))
    (hex : ∀ j ≤ k, let r := fun n w =>
        (m n w - ∑ i ∈ Finset.range j, c i w * d n ^ i) / d n ^ j
      (∃ C, ∀ n, ∀ᵐ w ∂ν, ‖r n w‖ ≤ C) ∧
      (∀ᵐ w ∂ν, Tendsto (fun n => r n w) atTop (𝓝 (c j w)))) :
    M.Multiplier ν (c k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨⟨C, hb⟩, ht⟩ := hex k le_rfl
    refine hm.multiplier (q := fun n w => ∑ i ∈ Finset.range k, c i w * d n ^ i)
      (d := fun n => d n ^ k) ?_ ?_ (hc k le_rfl) hb ht
    · intro n
      suffices ∀ j, j ≤ k → M.Multiplier ν
          (fun w => ∑ i ∈ Finset.range j, c i w * d n ^ i) from this k le_rfl
      intro j
      induction j with
      | zero =>
        intro _
        simpa only [Finset.range_zero, Finset.sum_empty] using Multiplier.const M ν 0
      | succ j hj =>
        intro hjk
        have hj' := ih j hjk (fun i hi => hc i (by omega)) (fun i hi => hex i (by omega))
        intro h hh
        simp only [Finset.sum_range_succ, mul_add]
        exact (hj (by omega) hh).add (hj'.scale _ hh)
    · intro n
      exact Finset.measurable_fun_sum _ fun j hj =>
        (hc j (Finset.mem_range.mp hj).le).mul_const _

end Rati.SLT.BinaryEvidence.HistoryModel
