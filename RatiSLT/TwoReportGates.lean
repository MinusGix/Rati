/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportLists

/-!
# The only two-action gates that can identify arbitrary lists

Missing the odd term confuses the two endpoints. Missing the even
term confuses their fair mixture with a neutral person. These exact
collisions persist at every attenuation and over every channel.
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

def point (z : Signal) : Population := ⟨Measure.dirac z, inferInstance⟩

def high : Signal := ⟨1, by constructor <;> norm_num⟩

def low : Signal := ⟨-1, by constructor <;> norm_num⟩

def extremes : Population :=
  populationMix (point high) (point low) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)

theorem point_moment (x : Signal) (k : ℕ) : moment k (point x) = x.val ^ k :=
  integral_dirac _ _

theorem point_linked (x : Signal) (z : ℝ) (k : ℕ) :
    linkedMoment z k (point x) = tanh (z * x.val) ^ k :=
  integral_dirac _ _

theorem extremes_mean : moment 1 extremes = 0 := by
  rw [moment, extremes, populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
  norm_num [populationMean, point, high, low, power]

theorem extremes_second : moment 2 extremes = 1 := by
  rw [moment, extremes, populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
  norm_num [populationMean, point, high, low, power]

theorem extremes_linked (z : ℝ) : linkedMoment z 1 extremes = 0 := by
  let f := fun x : Signal => tanh (z * x.val) ^ 1
  change populationMean f extremes = _
  rw [extremes, populationMean_mix _ _ _ _ _ (linked_integrable _ _ _) (linked_integrable _ _ _)]
  norm_num [f, populationMean, point, high, low, Real.tanh_neg]

omit [MetricSpace D] in
theorem collision (h : Separates (survey L d Q) F)
    (e : ∀ i, yes Q (d i) μ true = yes Q (d i) ν true) : F μ = F ν := by
  by_contra hn
  have ht := h μ ν hn
  have eq (i : ℕ) : survey L d Q i μ = survey L d Q i ν := by rw [survey, survey, prob_ext (e i)]
  simp only [eq, tvDist_self, sub_zero] at ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds ht)

theorem needs_both (h : Separates (survey L d Q) id) : mixed Q := by
  constructor
  · intro he
    have h' : point high = point low := collision
      (μ := point high) (ν := point low) h (fun i => by
      rw [probability, probability, he, point_linked, point_linked, point_linked, point_linked]
      simp [high, low, Real.tanh_neg])
    have hu := congrArg (moment 1) h'
    norm_num [point_moment, high, low] at hu
  intro he
  have h' : extremes = point zeroSignal := collision
    (μ := extremes) (ν := point zeroSignal) h (fun i => by
    rw [probability, probability, he, extremes_linked, point_linked]
    simp [zeroSignal])
  have hu := congrArg (moment 2) h'
  norm_num [point_moment, zeroSignal, extremes_second] at hu

open MeasureTheory.LevyProkhorov in
theorem exact_lists_iff (hs : Vanishing (design N d)) :
    (∀ e : ℕ → Population, ∃ R, Exact (fun i j => survey L d Q i (e j)) e R) ↔
      mixed Q ∧ ∀ k, 0 < k → LinkEnough (design N d) L k := by
  refine ⟨fun h => ?_, fun ⟨hQ, ha⟩ e => exact_list e hQ hs ha⟩
  let f := probabilityMeasureHomeomorph (Ω := Signal)
  have ht (e : ℕ → Population) : ∃ R,
      Exact (fun i j => survey L d Q i (e j)) (f ∘ e) R := by
    obtain ⟨R, hr⟩ := h e
    exact ⟨_, hr.map f⟩
  have hu : Separates (survey L d Q) f := by
    apply separates_iff_lists.mpr
    intro e
    obtain ⟨R, hr⟩ := ht e
    exact ⟨R, hr.consistent⟩
  have he : mixed Q := needs_both fun μ ν hn => hu μ ν (f.injective.ne hn)
  exact ⟨he, (fromMoments_law_iff (fun h hj => h.lower hj)).mp
    ((lists_iff he hs f.continuous).mp ht)⟩

theorem deterministic_iff (b : Row 2 → Bool) (hs : Vanishing (design N d)) :
    (∀ e : ℕ → Population,
      ∃ R, Exact (fun i j => survey L d (Channel.ofDet b) i (e j)) e R) ↔
      IsGate b ∧ ∀ k, 0 < k → LinkEnough (design N d) L k := by
  rw [exact_lists_iff hs, mixed_iff]

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
