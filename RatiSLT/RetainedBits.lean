/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RetainedVotes
import Rati.Math.DivergentSchedule

/-!
# One deterministic question per retained panel is universal

Choose a schedule once, using the panel design and links.
Its output serves every continuous decision on the whole set of
populations as well as any local survey with feedback.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k j : ℕ} {μ ν : Population}

/-- The order and accuracy chosen on each date do not depend on
the target, any of the replies or the unknown population. -/
theorem deterministic_cover (hs : Vanishing S) (L : Links S Y) :
    ∃ b : ∀ i, Row (S.m i) → Bool, CoversOrders S L (fun i => Channel.ofDet (b i)) := by
  let w (a : ℕ × ℕ) := linkWeight S L (a.1 + 1)
  obtain ⟨q, hq⟩ := Rati.Math.divergent_schedule w (fun a => linkWeight_nonneg _ _ _)
  let ε (a : ℕ × ℕ) : ℝ := 1 / (a.2 + 1 : ℝ)
  choose b hb using fun a : ℕ × ℕ =>
    retained_votes hs L (Nat.succ_pos a.1) (by unfold ε; positivity : 0 < ε a)
  refine ⟨fun i => b (q i) i, ?_⟩
  intro k hk ha μ ν hn hsum
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (div_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
    (by norm_num : (0:ℝ) < 3))
  cases k with
  | zero => contradiction
  | succ k =>
    let a := (k, n)
    obtain ⟨c, hc, ht⟩ := hb a μ ν (by
      change 3 * (1 / (n + 1 : ℝ)) < |moment (k+1) μ - moment (k+1) ν|
      linarith only [(lt_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp hn'])
    apply hq a ha
    refine Summable.of_norm_bounded_eventually_nat (hsum.mul_left c⁻¹) ?_
    filter_upwards [ht] with i hi
    rw [signal_det, signal_det]
    split
    · rename_i he
      rw [he, Real.norm_of_nonneg (linkWeight_nonneg _ _ _ _), le_inv_mul_iff₀ hc]
      exact hi
    rw [norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg (total_nonneg _) (sq_nonneg _))

variable {D : Type*} [MetricSpace D] {F : Population → D}

theorem withHistory_iff (hs : Vanishing S) (hf : Continuous F) :
    WithHistory L S.individual F ↔ FromMoments (RetainedOrder S L) F := by
  obtain ⟨b, h⟩ := deterministic_cover hs L
  exact (h.feedback_iff hs hf).trans (h.estimable_iff hs hf)

theorem withHistory_moment_iff (hs : Vanishing S) (hk : 0 < k) :
    WithHistory L S.individual (moment k) ↔ RetainedOrder S L k :=
  (withHistory_iff hs (continuous_moment _)).trans (from_retained_moment_iff S L hk)

open MeasureTheory.LevyProkhorov in
theorem withHistory_law_iff (hs : Vanishing S) :
    WithHistory L S.individual (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      ∀ j, 0 < j → RetainedOrder S L j :=
  (withHistory_iff hs probabilityMeasureHomeomorph.continuous).trans (from_retained_law_iff S L)

/-- One common bit per panel recovers every continuously estimable
decision available from the raw archive on noiseless links. -/
theorem full_retained_iff (hs : Vanishing S) (ht : ∀ i, BinaryLink.total (L i) = S.N i)
    {b : ∀ i, Channel (Row (S.m i)) Bool ℝ} (h : CoversOrders S L b) (hf : Continuous F) :
    Estimable (retained L S.individual b) F ↔ Estimable S.pooled F := by
  rw [h.estimable_iff hs hf, pooled_estimable_iff hs hf]
  have he : RetainedOrder S L = Pooled S := funext fun _ => propext (retainedOrder_full ht)
  rw [he]

/-- The representation is selected before the decision. -/
theorem universal_retained (hs : Vanishing S) (L : Links S Y) :
    ∃ b : ∀ i, Row (S.m i) → Bool, ∀ f : Population → D, Continuous f →
      (WithHistory L S.individual f ↔
        Estimable (retained L S.individual (fun i => Channel.ofDet (b i))) f) := by
  obtain ⟨b, h⟩ := deterministic_cover hs L
  exact ⟨b, fun _ hf => h.feedback_iff hs hf⟩

end Rati.SLT.DiscountProbe.FreshPanel
