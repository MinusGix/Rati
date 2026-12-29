/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BoundaryWindows

/-! # The endpoint mixtures of a reward posterior

A deterministic sequence of target probabilities can have the
whole unit interval as its set of limit points. Applying this sequence
to the disjoint bands realizes every mixture of the two endpoint
rewards on a single path. Each subsequence works for all continuous
payoffs at once.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Filter Set ProductModel ProductModel.Edge ScaleIdentity SignRule
open scoped ENNReal Topology

variable {μ : Measure ℝ} {u r a b c ε : ℝ} {g : ℝ → ℝ}
  {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {W : ℕ → ℝ → ℝ}
  {B : ConcentrationBands μ W} {p : ℕ → ℝ} {P : SignRule}
variable {φ : ℕ → ℕ} {t : ℝ}

open TopologicalSpace in
theorem recurrent_targets :
    ∃ p : ℕ → ℝ, (∀ j, p j ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, MapClusterPt t atTop p := by
  let I := ↥(Ioo (0 : ℝ) 1)
  have : Nonempty I := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  let D := denseSeq I
  refine ⟨fun j => (D (Nat.unpair j).1).val, fun _ => Subtype.property _, ?_⟩
  intro t ht
  refine mapClusterPt_iff_frequently.mpr fun S hS => ?_
  obtain ⟨ε, he, hs⟩ := Metric.mem_nhds_iff.mp hS
  have hc : t ∈ closure (Ioo (0 : ℝ) 1) := by rwa [closure_Ioo zero_ne_one]
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hc _ (half_pos he)
  obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq I) ⟨y, hy⟩ _ (half_pos he)
  refine frequently_atTop.mpr fun N => ⟨Nat.pair k N, Nat.right_le_pair _ _, hs ?_⟩
  rw [Nat.unpair_pair, Metric.mem_ball, dist_comm]
  exact (dist_triangle t y _).trans_lt ((add_lt_add hd hk).trans_eq (add_halves ε))

/-- The complete set of subsequential limits tested against continuous
payoffs. A single subsequence has to work for all the tests. -/
def AllEndpointMixtures (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (μ : Measure ℝ) (r : ℝ) : Prop :=
  ∀ A : (ℝ → ℝ) → ℝ, (∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ g : ℝ → ℝ, Continuous g → Tendsto (H.latentReport X ω μ g ∘ φ) atTop (𝓝 (A g))) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∀ g : ℝ → ℝ, Continuous g → mix t (g r) (g (-r)) = A g

namespace SignalPath
variable (h : H.SignalPath u X ω) [IsFiniteMeasure μ] (hu : |u| ≤ 1)
  (hr : priorRadius μ ≤ |u|) (hμ : μ ProductModel.unitInterval ≠ 0)
include h hu hr hμ

theorem sign_bounds (P : SignRule) (n : ℕ) :
    H.latentReport X ω μ P.chance n ∈ Icc (0 : ℝ) 1 := by
  have hs := (h.radial hu).selects hμ hr
  have hh := (integral_payoff_bounds (hs.integrable n)
    (ae_of_all _ fun _ => (hs.pos n _).le) P.measurable.aestronglyMeasurable
      (ae_of_all _ P.unit)).2
  exact ⟨(le_div_iff₀ (hs.evidence n)).mpr hh.1, (div_le_iff₀ (hs.evidence n)).mpr hh.2⟩

theorem sign_limit (hφ : Tendsto φ atTop atTop)
    (ht : Tendsto (H.latentReport X ω μ P.chance ∘ φ) atTop (𝓝 t)) (hg : Continuous g) :
    Tendsto (H.latentReport X ω (P.prior μ) g ∘ φ) atTop
      (𝓝 (mix t (g (priorRadius μ)) (g (-priorRadius μ)))) := by
  have hc : Continuous (fun p => mix p (g (priorRadius μ)) (g (-priorRadius μ))) := by
    unfold mix
    fun_prop
  have he := ((P.mixture (h.radial hu) hμ hr hg).comp hφ).add
    ((hc.tendsto t).comp ht)
  rw [zero_add] at he
  exact he.congr fun n => sub_add_cancel _ _

theorem sign_clusters (P : SignRule) (g : ℝ → ℝ) (hg : Continuous g) (c : ℝ) :
    MapClusterPt c atTop (H.latentReport X ω (P.prior μ) g) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, MapClusterPt t atTop (H.latentReport X ω μ P.chance) ∧
        mix t (g (priorRadius μ)) (g (-priorRadius μ)) = c := by
  constructor
  · intro hc
    obtain ⟨φ, hφ, ht⟩ := hc.tendsto_subseq
    obtain ⟨t, hh, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
      (x := H.latentReport X ω μ P.chance ∘ φ) fun n => h.sign_bounds hu hr hμ P _
    have hs := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    exact ⟨t, hh, MapClusterPt.of_comp hs he.mapClusterPt,
      tendsto_nhds_unique (h.sign_limit hu hr hμ hs he hg) (ht.comp hψ.tendsto_atTop)⟩
  rintro ⟨t, _, hh, rfl⟩
  obtain ⟨φ, hφ, ht⟩ := hh.tendsto_subseq
  exact MapClusterPt.of_comp hφ.tendsto_atTop
    (h.sign_limit hu hr hμ hφ.tendsto_atTop ht hg).mapClusterPt

theorem all_mixtures (hfull : ∀ t ∈ Icc (0 : ℝ) 1,
    MapClusterPt t atTop (H.latentReport X ω μ P.chance)) :
    H.AllEndpointMixtures X ω (P.prior μ) (priorRadius μ) := by
  intro A
  constructor
  · rintro ⟨φ, hφ, ha⟩
    obtain ⟨t, hh, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
      (x := H.latentReport X ω μ P.chance ∘ φ) fun _ => h.sign_bounds hu hr hμ P _
    have hs := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    exact ⟨t, hh, fun g hg => tendsto_nhds_unique
      (h.sign_limit hu hr hμ hs he hg) ((ha g hg).comp hψ.tendsto_atTop)⟩
  rintro ⟨t, ht, he⟩
  obtain ⟨φ, hφ, hs⟩ := (hfull t ht).tendsto_subseq
  refine ⟨φ, hφ, fun g hg => ?_⟩
  rw [← he g hg]
  exact h.sign_limit hu hr hμ hφ.tendsto_atTop hs hg

theorem window_clusters (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) (hf : B.assigns P p)
    (ht : MapClusterPt t atTop p) :
    MapClusterPt t atTop (H.latentReport X ω μ P.chance) := by
  obtain ⟨φ, hφ, hs⟩ := h.visits B
  obtain ⟨ψ, hψ, he⟩ := ht.tendsto_subseq
  have hm : Tendsto (fun j => dist (p j) (H.latentReport X ω μ P.chance (φ j)))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ bandError_zero
    filter_upwards [h.window_chance hu hr hμ hp hf] with j hj
    rw [dist_comm, Real.dist_eq]
    exact (hj _ (hs j)).le
  exact MapClusterPt.of_comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    (he.congr_dist (hm.comp hψ.tendsto_atTop)).mapClusterPt

end SignalPath
end Rati.SLT.DiscountProbe.ProbePlan
