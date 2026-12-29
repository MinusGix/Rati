/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MovingExperiments
import RatiSLT.MatchingAnchors

/-! # A necessary record length for pointwise consistency

If short records recur, an estimator cannot learn a continuous
target that distinguishes populations matching through the
corresponding order. The number of people can grow arbitrarily fast.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {D : Type*} [MetricSpace D]
    {F : Population → D} {R : Rule S.Data D}

theorem continuous_record (m : ℕ) (d : ℝ) (w : Row m) :
    Continuous fun μ => (records m d).population μ w := by
  apply continuous_populationMean
  change Continuous fun x : Signal => (choice (d * x.val)).iid m w
  simp only [ProbDist.iid_apply]
  exact continuous_finsetProd _ fun j _ =>
    (ProbePlan.continuous_choice (w j)).comp (continuous_const.mul continuous_subtype_val)

theorem Schedule.continuous_experiment (S : Schedule) (i : ℕ) (w : S.Data i) :
    Continuous fun μ => S.experiments i μ w := by
  simp only [experiments, ProbDist.iid_apply]
  exact continuous_finsetProd _ fun _ _ => continuous_record _ _ _

theorem distinct_anchors (k : ℕ) : ∃ a : Fin k → Signal, Function.Injective a := by
  have : Infinite Signal := (Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).to_subtype
  exact ⟨fun j => Infinite.natEmbedding Signal (j : ℕ),
    (Infinite.natEmbedding Signal).injective.comp Fin.val_injective⟩

/-- Short rows impose an information constraint even for pointwise
consistency. The indistinguishable alternatives at each stage can
depend on i, so this uses the Baire-space argument. -/
theorem record_length (hs : Vanishing S) (hc : Consistent S.experiments F R)
    (hf : Continuous F) (ha : MatchBelow k μ ν) (h : F μ ≠ F ν) :
    ∀ᶠ i in atTop, k ≤ S.m i := by
  by_contra hn
  have hshort : ∃ᶠ i in atTop, S.m i < k :=
    (not_eventually.mp hn).mono fun _ hi => lt_of_not_ge hi
  obtain ⟨_, hi⟩ := hshort.exists
  obtain ⟨a, hA⟩ := distinct_anchors k
  have he : ∀ s, F (anchored a μ s) = F (anchored a ν s) := by
    refine hc.moving (hf.comp (continuous_anchored a μ)) (hf.comp (continuous_anchored a ν))
      (fun i w => (S.continuous_experiment i w).comp (continuous_anchored a ν)) ?_
    intro s
    obtain ⟨t, ht, he⟩ := ha.moving_weights (lt_of_le_of_lt (Nat.zero_le _) hi) hs hA s
    refine ⟨t, ht, (hshort.and_eventually he).mono fun i hh => ?_⟩
    unfold Schedule.experiments
    rw [hh.2 _ hh.1]
  exact h (tendsto_nhds_unique ((hf.tendsto μ).comp (anchored_tendsto a μ))
    (((hf.tendsto ν).comp (anchored_tendsto a ν)).congr fun _ => (he _).symm))

end Rati.SLT.DiscountProbe.FreshPanel
