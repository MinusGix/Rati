/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchLocalLimit
import Rati.Learning.BinaryRelay

/-!
# Comparing individual and joint access to the records

With joint access, the two requirements separate. Sufficiently many
raw records must inform the decision and there must be enough total
strength to transmit it. No feedback or randomization is required.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

def JointAvailable (S : Schedule) {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    (L : Links S Y) (k : ℕ) : Prop :=
  Available S k ∧ Tendsto (fun i => BinaryLink.total (L i)) atTop atTop

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k : ℕ} {D : Type*} [MetricSpace D]
    {F : Population → D} {μ ν : Population}

theorem JointAvailable.lower (h : JointAvailable S L k) {j : ℕ} (hj : j ≤ k) :
    JointAvailable S L j := ⟨h.1.lower hj, h.2⟩

theorem LinkAvailable.joint (h : LinkAvailable S L k) : JointAvailable S L k := by
  refine ⟨⟨h.1, tendsto_atTop_mono (fun i => ?_) h.2⟩, h.2.grows⟩
  exact mul_le_mul_of_nonneg_right (total_bound _) (by unfold info; positivity)

theorem from_joint (hs : Vanishing S) (hf : Continuous F) (h : Central L S.experiments F) :
    FromMoments (JointAvailable S L) F := by
  obtain ⟨_, hu⟩ := h.raw
  exact fromMoments_of_separation fun hk ha hn =>
    ⟨available_of_consistent hs hu hf hk ha hn, h.grows (infinite_population_target hf hn)⟩

theorem FromMoments.joint (h : FromMoments (JointAvailable S L) F)
    (hs : Vanishing S) (hf : Continuous F) : Joint L S.experiments F := by
  have : Nonempty Population := ⟨neutral⟩
  by_cases hg : Tendsto (fun i => BinaryLink.total (L i)) atTop atTop
  · apply joint_of_estimable (isCompact_range hf) hg
    apply (estimable_iff_available hs hf).mpr
    exact fun μ ν e => h μ ν fun j hj h' => e j hj h'.1
  have he (μ : Population) : F neutral = F μ := h _ _ fun _ _ hj => (hg hj.2).elim
  refine ⟨fun _ _ _ => false, fun _ _ => F neutral, fun ε hε δ hδ => .of_forall fun i μ => ?_⟩
  simp [error, he μ, ProbDist.chance, hε.not_ge, ProbDist.expect_const, hδ.le]

theorem central_target_iff (hs : Vanishing S) (hf : Continuous F) :
    Central L S.experiments F ↔ FromMoments (JointAvailable S L) F :=
  ⟨from_joint hs hf, fun h => (h.joint hs hf).central⟩

theorem joint_iff (hs : Vanishing S) (hf : Continuous F) :
    Joint L S.experiments F ↔ FromMoments (JointAvailable S L) F :=
  ⟨fun h => from_joint hs hf h.central, fun h => h.joint hs hf⟩

theorem central_iff_joint (hs : Vanishing S) (hf : Continuous F) :
    Central L S.experiments F ↔ Joint L S.experiments F :=
  (central_target_iff hs hf).trans (joint_iff hs hf).symm

theorem central_moment_iff (hs : Vanishing S) (hk : 0 < k) :
    Central L S.experiments (moment k) ↔ JointAvailable S L k := by
  obtain ⟨μ, ν, _, hn⟩ := moment_pair hk
  have : Nonempty Population := ⟨neutral⟩
  rw [central_iff (isCompact_range (continuous_moment _))
    (infinite_population_target (continuous_moment _) hn), JointAvailable,
    available_iff_consistent_moment hs hk]

theorem joint_moment_iff (hs : Vanishing S) (hk : 0 < k) :
    Joint L S.experiments (moment k) ↔ JointAvailable S L k :=
  (central_iff_joint hs (continuous_moment _)).symm.trans (central_moment_iff hs hk)

/-- A fixed positive fraction of the strength of noiseless links
preserves every continuous decision, even with individual questions. -/
theorem fixed_iff_raw (hs : Vanishing S) (hf : Continuous F) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in atTop, c * S.N i ≤ BinaryLink.total (L i)) :
    Fixed L S.individual F ↔ Estimable S.experiments F := by
  rw [fixed_iff hs hf, estimable_iff_available hs hf]
  have ha (j : ℕ) (hj : Available S j) : LinkAvailable S L j := by
    refine ⟨hj.1, tendsto_atTop_mono' _ ?_ (hj.2.const_mul_atTop hc)⟩
    filter_upwards [h] with i hi
    rw [effective, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi (by unfold info; positivity)
  exact ⟨fun hu μ ν he => hu μ ν fun j hj h' => he j hj h'.joint.1,
    fun hu μ ν he => hu μ ν fun j hj h' => he j hj (ha _ h')⟩

end Rati.SLT.DiscountProbe.FreshPanel
