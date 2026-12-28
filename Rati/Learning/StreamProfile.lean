/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StreamRegions

/-!
# Simultaneous confidence from a time-varying statistic

At each horizon the statistic approximates a continuous function of
the unknown parameter. It suffices that its error vanishes uniformly
in probability and the functions eventually separate each incompatible
pair. No common separation rate or independence between checks is needed.
-/

noncomputable section
namespace Rati.Learning.Classification

open Function Set Filter MeasureTheory ProbDist
open scoped Topology ENNReal

variable {Θ W E A Z : Type*} [TopologicalSpace W] [MetricSpace Z]
  [MeasurableSpace E]

/-- A statistic and its predicted values, separating the parameters in
a compact model up to the specified compatibility sets. -/
structure StreamProfile (P : W → Measure (ℕ → E)) (K : Set W) (V : W → Set W)
    (Z : Type*) [MetricSpace Z] where
  read : ∀ n, (Fin n → E) → Z
  predict : ℕ → W → Z
  continuous : ∀ n, Continuous (predict n)
  accurate : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ w ∈ K,
    (P w).real {s | ε < dist (read n (samplePrefix n s)) (predict n w)} ≤ η
  separates : ∀ w ∈ K, ∀ v ∈ K, v ∉ V w → ∃ ε > (0 : ℝ),
    ∀ᶠ n in atTop, ε ≤ dist (predict n w) (predict n v)

namespace StreamProfile

variable {P : W → Measure (ℕ → E)} {K : Set W} {V : W → Set W}
  (H : StreamProfile P K V Z) {δ : ℝ}

def tolerance (j : ℕ) := (1 : ℝ) / (j + 1)

def test (N : ℕ → ℕ) (j : ℕ) (a : Fin (N j) → E) :=
  {w | dist (H.read (N j) a) (H.predict (N j) w) ≤ tolerance j}

theorem test_closed (N : ℕ → ℕ) (j : ℕ) (a : Fin (N j) → E) :
    IsClosed (H.test N j a) :=
  isClosed_le (continuous_const.dist (H.continuous _)) continuous_const

variable {N : ℕ → ℕ} {w v : W} {s : ℕ → E}

theorem compatible (hn : Tendsto N atTop atTop) (hw : w ∈ K) (hv : v ∈ K)
    (h : ∀ᶠ j in atTop, w ∈ H.test N j (samplePrefix (N j) s))
    (h' : ∀ᶠ j in atTop, v ∈ H.test N j (samplePrefix (N j) s)) : v ∈ V w := by
  by_contra hne
  obtain ⟨ε,hε,he⟩ := H.separates w hw v hv hne
  have ht : Tendsto tolerance atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj,hj',hl,hu⟩ := (h.and (h'.and ((hn.eventually he).and
    (ht.eventually (gt_mem_nhds (half_pos hε)))))).exists
  have hd := (dist_triangle_left (H.predict (N j) w) (H.predict (N j) v)
    (H.read (N j) (samplePrefix (N j) s))).trans (add_le_add hj hj')
  exact (hl.trans hd).not_gt (by linarith only [hu])

variable [∀ w, IsProbabilityMeasure (P w)]

theorem schedule (hδ : 0 < δ) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧ ∀ w ∈ K,
      (∑' j, P w {s | w ∉ H.test N j (samplePrefix (N j) s)}) ≤ ENNReal.ofReal δ := by
  have he (j : ℕ) := ((eventually_ge_atTop j).and (H.accurate (tolerance j)
    (by unfold tolerance; positivity) (δ / 2 / 2 ^ j) (by positivity))).exists
  choose N hn ha using he
  refine ⟨N, tendsto_atTop_mono hn tendsto_id, fun w hw => ?_⟩
  have hs := hasSum_geometric_two' δ
  have hb : ENNReal.ofReal δ = ∑' j : ℕ, ENNReal.ofReal (δ / 2 / 2 ^ j) :=
    (congrArg ENNReal.ofReal hs.tsum_eq).symm.trans
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs.summable)
  rw [hb]
  refine tsum_le_tsum fun j => ?_
  have ht := ENNReal.ofReal_le_ofReal (ha j w hw)
  rw [ofReal_measureReal] at ht
  simpa only [test, mem_ofPred_eq, not_le] using ht

include H in
theorem confidence (hk : IsCompact K) (q : Θ → W) (hq : ∀ θ, q θ ∈ K) (f : Θ → A)
    (hδ : 0 < δ) :
    ∃ C : Regions E A, StreamConfidence (P ∘ q) f C δ ∧
      ∀ θ m, MenuAround q f (V (q θ)) m →
        ∀ᵐ s ∂P (q θ), ∀ᶠ n in atTop, Short m (C n (samplePrefix n s)) := by
  obtain ⟨N,hn,he⟩ := H.schedule hδ
  refine ⟨Checkpoints.regions (H.test N) q f, fun θ => ?_, fun θ m hm => ?_⟩
  · have hl := (measure_iUnion_le (μ := P (q θ))
      (fun j => {s | q θ ∉ H.test N j (samplePrefix (N j) s)})).trans (he _ (hq θ))
    have hu := (measure_mono (μ := P (q θ))
      (Checkpoints.excludes_subset (H.test N) q f θ)).trans hl
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hδ.le)
  have hs := ae_eventually_notMem (μ := P (q θ))
    (s := fun j => {s | q θ ∉ H.test N j (samplePrefix (N j) s)})
    (ne_of_lt (lt_of_le_of_lt (he _ (hq θ)) ENNReal.ofReal_lt_top))
  filter_upwards [hs] with s hs'
  simp only [not_not] at hs'
  exact Checkpoints.eventually_short (H.test N) q f (H.test_closed N) hk hq θ hm hs'
    (fun _ hv h => H.compatible hn (hq θ) hv hs' h)

end StreamProfile

end Rati.Learning.Classification
