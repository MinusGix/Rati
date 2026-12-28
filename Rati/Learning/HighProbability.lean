/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Real

/-! # A filter of events of probability tending to one

A point is a pair consisting of a horizon and a realization. Using
outer probabilities of failure allows events without measurability
proofs. The filter directly expresses both convergence in probability
to constants and the usual deterministic limits.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : Filter ι}

def highProbability (P : Measure Ω) [IsProbabilityMeasure P] (L : Filter ι) :
    Filter (ι × Ω) where
  sets := {s | Tendsto (fun i => P.real {ω | (i, ω) ∉ s}) L (𝓝 0)}
  univ_sets := by simp [tendsto_const_nhds]
  sets_of_superset := by
    intro s t hs hst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => measureReal_nonneg) (fun _ => measureReal_mono fun _ h h' => h (hst h'))
  inter_sets := by
    intro s t hs ht
    have he := Tendsto.add hs ht
    rw [add_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => measureReal_nonneg) fun i => ?_
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    exact fun _ h => or_iff_not_imp_left.mpr fun h' h'' => h ⟨of_not_not h', h''⟩

namespace highProbability

theorem eventually_iff {p : ι × Ω → Prop} :
    (∀ᶠ z in highProbability P L, p z) ↔
      Tendsto (fun i => P.real {ω | ¬ p (i, ω)}) L (𝓝 0) := Iff.rfl

theorem map_fst (P : Measure Ω) [IsProbabilityMeasure P] (L : Filter ι) :
    map Prod.fst (highProbability P L) = L := by
  ext s
  rw [mem_map]
  change Tendsto (fun i => P.real {ω | i ∉ s}) L (𝓝 0) ↔ ∀ᶠ i in L, i ∈ s
  constructor
  · intro h
    filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact of_not_not fun hn => by simp [hn] at hi
  · intro h
    exact tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi])

theorem fst (P : Measure Ω) [IsProbabilityMeasure P] (L : Filter ι) :
    Tendsto Prod.fst (highProbability P L) L := (map_fst P L).le

theorem deterministic {f : ι → E} {l : Filter E} :
    Tendsto (fun z => f z.1) (highProbability P L) l ↔ Tendsto f L l := by
  change Tendsto (f ∘ Prod.fst) (highProbability P L) l ↔ _
  rw [← tendsto_map'_iff (f := f) (g := Prod.fst), map_fst]

theorem constant [PseudoMetricSpace E] {X : ι → Ω → E} {a : E} :
    TendstoInMeasure P X L (fun _ => a) ↔
      Tendsto (fun z => X z.1 z.2) (highProbability P L) (𝓝 a) := by
  simp only [tendstoInMeasure_iff_measureReal_dist, Metric.tendsto_nhds (a := a),
    eventually_iff, not_lt]

/-- To prove an event holds with high probability, one can condition
the proof on a family of sets of arbitrarily high fixed confidence.
The horizon needed for the proof can depend on the confidence level. -/
theorem of_confidence {p : ι × Ω → Prop}
    (h : ∀ ε > (0 : ℝ), ∃ q : ι × Ω → Prop,
      (∀ᶠ i in L, P.real {ω | ¬ q (i, ω)} ≤ ε) ∧
        ∀ᶠ z in highProbability P L, q z → p z) :
    ∀ᶠ z in highProbability P L, p z := by
  refine eventually_iff.mpr (tendsto_order.mpr ⟨fun _ hε =>
    Eventually.of_forall fun _ => hε.trans_le measureReal_nonneg, fun ε hε => ?_⟩)
  obtain ⟨q, hq, he⟩ := h _ (half_pos hε)
  filter_upwards [hq, (eventually_iff.mp he).eventually (gt_mem_nhds (half_pos hε))]
    with i hq hi
  refine lt_of_le_of_lt (le_trans (measureReal_mono ?_) (measureReal_union_le _ _))
    ((add_lt_add_of_le_of_lt hq hi).trans_eq (add_halves ε))
  intro ω hω
  by_cases h : q (i, ω)
  · exact Or.inr fun e => hω (e h)
  exact Or.inl h

end highProbability
end Rati.Learning
