/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportGates
import RatiSLT.PopulationScalar

/-!
# Which moment survives a single two-action question?

After subtracting the baseline, the leading nonzero power of the
attenuation gives a recoverable population statistic. A smaller
remainder can distinguish fixed pairs while vanishing on this scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {Q : Question}
    {D : Type*} [MetricSpace D] {F : Population → D} {μ ν : Population} {k : ℕ}

def Tracks (Q : Question) (k : ℕ) :=
  ∃ c : ℝ, c ≠ 0 ∧ ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ z > 0, ∀ μ : Population,
      |(yes Q z μ true - constant Q) / (c * z ^ k) - moment k μ| ≤ e z

theorem tracks_mean (h : linear Q ≠ 0) : Tracks Q 1 := by
  refine ⟨linear Q, h, fun z => |quadratic Q / linear Q| * z + z ^ 2, ?_, fun z hz μ => ?_⟩
  · have ht : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.const_mul |quadratic Q / linear Q|).add (ht.pow 2)
  apply (abs_sub_le _ (scaledMoment z 1 μ) _).trans
  refine add_le_add ?_ (by simpa using scaled_bias hz 1 μ)
  have he : (yes Q z μ true - constant Q) / (linear Q * z ^ 1) - scaledMoment z 1 μ =
      quadratic Q / linear Q * (linkedMoment z 2 μ / z) := by
    rw [probability, linked_scaled hz.ne' 1, pow_one]
    field_simp
    ring
  rw [he, abs_mul, abs_div (linkedMoment _ _ _), abs_of_pos hz]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hz).mpr
    (by rw [← sq]; exact linked_bound hz _ _)) (abs_nonneg _)

theorem tracks_second (h : linear Q = 0) (h' : quadratic Q ≠ 0) : Tracks Q 2 := by
  refine ⟨quadratic Q, h', fun z => 2 * z ^ 2, ?_, fun z hz μ => ?_⟩
  · have ht : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (ht.pow 2).const_mul 2
  have he : (yes Q z μ true - constant Q) / (quadratic Q * z ^ 2) = scaledMoment z 2 μ := by
    rw [probability, h, zero_mul, add_zero, add_sub_cancel_left, linked_scaled hz.ne']
    field_simp
  rw [he]
  simpa using scaled_bias hz 2 μ

theorem scalar (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (d : ℕ → ℝ) (Q : Question) :
    ScalarObservation (mixtures Signal) (survey L d Q) (fun i μ => yes Q (d i) μ true) :=
  scalar_replies (fun i => records 2 (d i)) (fun _ _ => continuous_record _ _ _) L (fun _ => Q)

theorem Tracks.estimable (h : Tracks Q k) (hs : Vanishing (design N d)) (hk : 0 < k)
    (he : LinkEnough (design N d) L k) : Estimable (survey L d Q) (moment k) := by
  obtain ⟨c, hc, e, he', hb⟩ := h
  have ht : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩
  have ha : Tendsto (fun i => c * d i ^ k) atTop (𝓝 0) := by
    have hd : Tendsto d atTop (𝓝 0) := hs.limit
    simpa [zero_pow hk.ne'] using (hd.pow k).const_mul c
  refine ⟨_, estimate_scaled (L := L) (p := fun i μ => yes Q (d i) μ)
    (b := fun _ => constant Q) ha (he'.comp ht) ?_ (hs.positive.mono fun i hi => hb _ hi)⟩
  refine ((budget_iff.mp he).2.const_mul_atTop (sq_pos_of_ne_zero hc)).congr fun i => ?_
  rw [mul_pow, mul_left_comm]

theorem Tracks.determines (h : Tracks Q k) (hs : Vanishing (design N d)) (hk : 0 < k)
    (hf : Continuous F) {R} (hc : Consistent (survey L d Q) F R)
    (e : moment k μ = moment k ν) : F μ = F ν := by
  obtain ⟨c, hne, r, hr, hb⟩ := h
  have ht : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩
  have ha := (scalar L d Q).transform (fun i => c * d i ^ k) (fun _ => constant Q)
    (hs.positive.mono fun _ hi => mul_ne_zero hne (pow_ne_zero _ hi.ne'))
  obtain ⟨x, y, _, hxy⟩ := moment_pair hk
  refine ha.limit hc hf ?_ ⟨x, y, hxy⟩ e
  intro ρ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hs.positive.mono fun _ hi => (Real.norm_eq_abs _).trans_le (hb _ hi ρ)) (hr.comp ht)

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
