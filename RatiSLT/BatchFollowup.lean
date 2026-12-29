/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchCommon
import Rati.Learning.BinaryRounds

/-!
# Follow-up questions without additional people or links

A fixed fraction of the link strength suffices for every available
moment. Ask the first group about a pilot mean. After observing
their replies, select one second mean calibrated to that estimate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {L : Links S Y}
    {N : ℕ → ℕ} {A : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {k : ℕ}

theorem LinkAvailable.share (h : LinkAvailable S L k)
    (ha : ∀ i, BinaryLink.total (L i) / 2 - 1 ≤ BinaryLink.total (A i)) :
    LinkAvailable {S with N := N} A k := by
  refine ⟨h.1, tendsto_atTop_mono' _ ?_ (h.2.const_mul_atTop
    (show (0 : ℝ) < 1 / 4 by norm_num))⟩
  filter_upwards [h.2.grows.eventually (eventually_ge_atTop 4)] with i hi
  change 1 / 4 * (BinaryLink.total (L i) * min 1 (info (S.m i) (S.d i)) ^ k) ≤
    BinaryLink.total (A i) * min 1 (info (S.m i) (S.d i)) ^ k
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [ha i]) (by unfold info; positivity)

theorem shared_mean {g : Signal → ℝ} (hs : Vanishing S) (hg : Continuous g)
    (h : Adaptive L S.individual (populationMean g))
    (ha : ∀ i, BinaryLink.total (L i) / 2 - 1 ≤ BinaryLink.total (A i)) :
    OneUniform A S.individual (populationMean g) := by
  have ht : Vanishing {S with N := N} := ⟨hs.positive, hs.limit⟩
  apply (one_mean_iff_adaptive (L := A) ht hg).mpr
  apply (adaptive_iff ht (continuous_populationMean hg)).mpr
  intro μ ν he
  exact (adaptive_iff hs (continuous_populationMean hg)).mp h μ ν
    fun j hj hp => he j hj (hp.share ha)

/-- Any family of learnable means stable under pilot error can be
evaluated at the unknown pilot mean in two successive groups. -/
theorem followup_means {I : ℕ → Type*} [∀ i, Nonempty (I i)] [∀ i, Fintype (I i)]
    (hs : Vanishing S) {f : Signal → ℝ} {g : ℝ → Signal → ℝ}
    {F : Population → ℝ} (hf : Continuous f) (hg : ∀ z, Continuous (g z))
    (ha : Adaptive L S.individual (populationMean f))
    (hb : ∀ z, Adaptive L S.individual (populationMean (g z)))
    (he : ∀ z μ, dist (populationMean (g z) μ) (F μ) ≤ dist z (populationMean f μ))
    (hi : Tendsto (fun i => Fintype.card (I i)) atTop atTop) :
    WithFollowup L S.individual I F := by
  have : Nonempty Population := ⟨neutral⟩
  choose m l A B cut left right using fun i => split_half (L i)
  refine ⟨m, l, A, B, cut, (shared_mean hs hf ha left).followup
    (g := fun z => populationMean (g z)) (isCompact_range (continuous_populationMean hf))
    (fun z => shared_mean hs (hg z) (hb z) ?_) he hi⟩
  intro i
  exact (sub_le_self _ one_pos.le).trans (right i)

end Rati.SLT.DiscountProbe.FreshPanel
