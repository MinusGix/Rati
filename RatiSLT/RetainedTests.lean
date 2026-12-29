/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RetainedLimit
import RatiSLT.ShortRecords
import RatiSLT.MomentArchive

/-!
# A sufficient test for a sequence of common questions

Signed yes probabilities are continuous affine functions on the
space of populations. Once a survey accumulates a divergent
squared gap for every accessible moment, one and the same retained
transcript serves every continuous decision the links allow.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k j : ℕ} {μ ν : Population}

variable {b : ∀ i, Channel (Row (S.m i)) Bool ℝ}

/-- Fill the available orders with one common question per stage. -/
def CoversOrders (S : Schedule) (L : Links S Y) (b : ∀ i, Channel (Row (S.m i)) Bool ℝ) :=
  ∀ k, 0 < k → RetainedOrder S L k → ∀ μ ν, moment k μ ≠ moment k ν →
    ¬ Summable (fun i => BinaryLink.total (L i) *
      (BinaryLink.signal S.individual b i μ - BinaryLink.signal S.individual b i ν)^2)

theorem signal_continuous (S : Schedule) (b : ∀ i, Channel (Row (S.m i)) Bool ℝ) (i : ℕ) :
    Continuous (BinaryLink.signal S.individual b i) := by
  unfold BinaryLink.signal
  simp only [signedMean, Schedule.individual, ProbDist.bind_apply]
  exact (continuous_const.mul (continuous_finsetSum _ fun w _ =>
    (continuous_record _ _ w).mul continuous_const)).sub continuous_const

theorem signal_mix (S : Schedule) (b : ∀ i, Channel (Row (S.m i)) Bool ℝ) (i : ℕ)
    (μ ν : Population) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u + v = 1) :
    BinaryLink.signal S.individual b i (populationMix μ ν hu hv he) =
      u * BinaryLink.signal S.individual b i μ + v * BinaryLink.signal S.individual b i ν := by
  let G := (records (S.m i) (S.d i)).postprocess (b i)
  have h := populationMean_mix (g := fun x => G.law x true) μ ν hu hv he
    (G.integrable _ _) (G.integrable _ _)
  simp only [BinaryLink.signal, signedMean, Schedule.individual, population,
    ← average_postprocess]
  change 2 * populationMean (fun x => G.law x true) (populationMix μ ν hu hv he) - 1 =
    u * (2 * populationMean (fun x => G.law x true) μ - 1) +
    v * (2 * populationMean (fun x => G.law x true) ν - 1)
  rw [h]
  linarith only [he]

theorem signal_estimate_moment (h : ∀ μ ν, moment k μ ≠ moment k ν →
    ¬ Summable (fun i => BinaryLink.total (L i) *
      (BinaryLink.signal S.individual b i μ - BinaryLink.signal S.individual b i ν)^2)) :
    Estimable (retained L S.individual b) (moment k) := by
  have : Nonempty Population := ⟨neutral⟩
  refine retained_estimate (signal_continuous S b) (continuous_moment k) ?_ h
  intro μ ν u v hu hv he
  exact ⟨populationMix μ ν hu hv he, populationMean_mix μ ν hu hv he
    (power_integrable _ _) (power_integrable _ _), fun i => signal_mix S b i μ ν hu hv he⟩

theorem continuous_retained (S : Schedule) (L : Links S Y)
    (b : ∀ i, Channel (Row (S.m i)) Bool ℝ) (n : ℕ) (w : History (Outputs S.N Y) n) :
    Continuous fun μ => retained L S.individual b n μ w := by
  simp only [retained, accumulated, replies, Schedule.individual,
    ProbDist.pi_apply, ProbDist.bind_apply]
  exact continuous_finsetProd _ fun _ _ => continuous_finsetProd _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => (continuous_finsetSum _ fun a _ =>
      (continuous_record _ _ a).mul continuous_const).mul continuous_const

def retainedFamily (S : Schedule) (L : Links S Y) (b : ∀ i, Channel (Row (S.m i)) Bool ℝ)
    (n : ℕ) : LawFamily Population (History (Outputs S.N Y) n) where
  law := retained L S.individual b n
  measurable w := (continuous_retained S L b n w).measurable

theorem CoversOrders.archive (h : CoversOrders S L b) (hs : Vanishing S) :
    MomentArchive (retainedFamily S L b) (RetainedOrder S L) := by
  refine ⟨fun k hk ha => signal_estimate_moment (S := S) (b := b) (L := L) (h k hk ha), ?_⟩
  intro μ ν he
  obtain ⟨c, hc, ht⟩ := retained_overlap hs (L := L) (μ := μ) (ν := ν)
    fun j hj hp => he ⟨j, hj, hp⟩
  exact ⟨c, hc, fun n => ht n _ (causal_retained b n)⟩

variable {D : Type*} [MetricSpace D] {F : Population → D}

theorem CoversOrders.estimable_iff (h : CoversOrders S L b) (hs : Vanishing S)
    (hf : Continuous F) :
    Estimable (retained L S.individual b) F ↔ FromMoments (RetainedOrder S L) F :=
  (h.archive hs).estimable_iff hf

theorem CoversOrders.feedback_iff (h : CoversOrders S L b) (hs : Vanishing S)
    (hf : Continuous F) :
    WithHistory L S.individual F ↔ Estimable (retained L S.individual b) F :=
  ⟨fun hh => (h.estimable_iff hs hf).mpr (from_history hs hh), withHistory_of_retained⟩

end Rati.SLT.DiscountProbe.FreshPanel
