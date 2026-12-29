/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeightedBlocks

/-! # Price curves determined by the current state

The decisions can come from different rules. Whenever the current
state converges along some subsequence, the historical shares must
tend to one below that limit and zero above it. This determines
every possible price curve, including all heights at the cutoff.
-/

namespace Rati.Learning.NormalRank

/-- The share below, above, and at a limiting cutoff. -/
noncomputable def cutoff (r v t : ℝ) := if t < r then 1 else if r < t then 0 else v

end Rati.Learning.NormalRank

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set NormalRank
open scoped Topology

variable {w Y : ℕ → ℝ} {d : ℝ → ℕ → Prop} {a b p r v : ℝ} {φ : ℕ → ℕ} {F : ℝ → ℝ}

/-- The same observation times are used at every price in the set. -/
def PriceCurve (w : ℕ → ℝ) (d : ℝ → ℕ → Prop) (s : Set ℝ) (F : ℝ → ℝ) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p ∈ s, Tendsto (fraction w (d p) ∘ φ) atTop (𝓝 (F p))

structure TracksPrices (w Y : ℕ → ℝ) (d : ℝ → ℕ → Prop) (a b : ℝ) : Prop where
  weights : Weights w
  bounded : ∀ i, w i ≤ 1
  compact : ∃ l u, ∀ i, Y i ∈ Icc l u
  cluster : ∀ r, MapClusterPt r atTop Y ↔ r ∈ Icc a b
  below : ∀ {φ : ℕ → ℕ} {p r : ℝ}, StrictMono φ → Tendsto (Y ∘ φ) atTop (𝓝 r) →
    p ∈ Icc a b → p < r → Tendsto (fraction w (d p) ∘ φ) atTop (𝓝 1)
  above : ∀ {φ : ℕ → ℕ} {p r : ℝ}, StrictMono φ → Tendsto (Y ∘ φ) atTop (𝓝 r) →
    p ∈ Icc a b → r < p → Tendsto (fraction w (d p) ∘ φ) atTop (𝓝 0)

namespace TracksPrices
variable (h : TracksPrices w Y d a b)
include h

theorem frequencies (hp : p ∈ Ioo a b) : AllFrequencies w (d p) := by
  have hl := hp.1.trans hp.2
  obtain ⟨φ, hφ, hx⟩ := ((h.cluster a).mpr (left_mem_Icc.mpr hl.le)).tendsto_subseq
  obtain ⟨ψ, hψ, hy⟩ := ((h.cluster b).mpr (right_mem_Icc.mpr hl.le)).tendsto_subseq
  exact AllFrequencies.of_clusters h.weights h.bounded
    (MapClusterPt.of_comp hφ.tendsto_atTop
      (h.above hφ hx (Ioo_subset_Icc_self hp) hp.1).mapClusterPt)
    (MapClusterPt.of_comp hψ.tendsto_atTop
      (h.below hψ hy (Ioo_subset_Icc_self hp) hp.2).mapClusterPt)

theorem along (hφ : StrictMono φ) (he : Tendsto (Y ∘ φ) atTop (𝓝 r)) : r ∈ Icc a b :=
  (h.cluster r).mp (MapClusterPt.of_comp hφ.tendsto_atTop he.mapClusterPt)

private theorem unique (ht : Tendsto φ atTop atTop)
    (hu : ∀ ψ : ℕ → ℕ, StrictMono ψ → StrictMono (φ ∘ ψ) → ∀ r,
      Tendsto (Y ∘ φ ∘ ψ) atTop (𝓝 r) → r = p) :
    Tendsto (Y ∘ φ) atTop (𝓝 p) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra! hb
  obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop hb
  obtain ⟨τ, hτ, hh⟩ := strictMono_subseq_of_tendsto_atTop (ht.comp hσ.tendsto_atTop)
  obtain ⟨l, u, hy⟩ := h.compact
  obtain ⟨r, _, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
    (x := Y ∘ φ ∘ σ ∘ τ) (fun _ => hy _)
  have hr := hu _ (hσ.comp (hτ.comp hψ)) (hh.comp hψ) r he
  subst r
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp he _ hε).exists
  exact (hσ' (τ (ψ n))).not_gt hn

theorem mixed (ht : Tendsto φ atTop atTop) (hp : p ∈ Icc a b)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hl : Tendsto (fraction w (d p) ∘ φ) atTop (𝓝 v)) :
    Tendsto (Y ∘ φ) atTop (𝓝 p) := by
  refine h.unique ht fun ψ hψ hh r he => ?_
  have hv' := hl.comp hψ.tendsto_atTop
  rcases lt_trichotomy p r with hy | hy | hy
  · exact (hv.2.ne (tendsto_nhds_unique hv' (h.below hh he hp hy))).elim
  · exact hy.symm
  exact (hv.1.ne' (tendsto_nhds_unique hv' (h.above hh he hp hy))).elim

theorem at_cutoff (hp : p ∈ Ioo a b) (hv : v ∈ Icc (0 : ℝ) 1) :
    MapClusterPt (p, v) atTop (fun n => (Y n, fraction w (d p) n)) := by
  let J := fun n => (Y n, fraction w (d p) n)
  have hh : IsClosed {v | MapClusterPt (p, v) atTop J} :=
    isClosed_setOfPred_clusterPt.preimage (continuous_const.prodMk continuous_id)
  rw [← closure_Ioo zero_ne_one] at hv
  refine closure_minimal ?_ hh hv
  intro y hy
  obtain ⟨φ, hφ, he⟩ := (((h.frequencies hp).cluster y).mpr
    (Ioo_subset_Icc_self hy)).tendsto_subseq
  have ht := hφ.tendsto_atTop
  have hl := h.mixed ht (Ioo_subset_Icc_self hp) hy he
  exact MapClusterPt.of_comp ht (hl.prodMk_nhds he).mapClusterPt


theorem realize (hr : r ∈ Icc a b) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Y ∘ φ) atTop (𝓝 r) ∧ ∀ p ∈ Ioo a b,
      Tendsto (fraction w (d p) ∘ φ) atTop (𝓝 (cutoff r v p)) := by
  have hh : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Y ∘ φ) atTop (𝓝 r) ∧
      (r ∈ Ioo a b → Tendsto (fraction w (d r) ∘ φ) atTop (𝓝 v)) := by
    by_cases hi : r ∈ Ioo a b
    · obtain ⟨φ, hφ, he⟩ := (h.at_cutoff hi hv).tendsto_subseq
      exact ⟨φ, hφ, he.fst_nhds, fun _ => he.snd_nhds⟩
    obtain ⟨φ, hφ, he⟩ := ((h.cluster _).mpr hr).tendsto_subseq
    exact ⟨φ, hφ, he, fun h' => (hi h').elim⟩
  obtain ⟨φ, hφ, he, hv⟩ := hh
  refine ⟨φ, hφ, he, fun p hp => ?_⟩
  unfold cutoff
  rcases lt_trichotomy p r with hl | hl | hl
  · rw [ite_eq_left hl]
    exact h.below hφ he (Ioo_subset_Icc_self hp) hl
  · subst p
    simpa using hv hp
  rw [ite_eq_right hl.not_gt, ite_eq_left hl]
  exact h.above hφ he (Ioo_subset_Icc_self hp) hl

/-- Any pointwise limiting curve determines where the current
state converges along the very same sequence of times. -/
theorem recovers (ht : Tendsto φ atTop atTop) (hr : r ∈ Icc a b)
    (he : ∀ p ∈ Ioo a b, Tendsto (fraction w (d p) ∘ φ) atTop (𝓝 (cutoff r v p))) :
    Tendsto (Y ∘ φ) atTop (𝓝 r) := by
  refine h.unique ht fun ψ hψ hh x hx => ?_
  have hm := h.along hh hx
  rcases lt_trichotomy r x with hl | hl | hl
  · obtain ⟨p, hp, hq⟩ := exists_between hl
    have hi : p ∈ Ioo a b := ⟨hr.1.trans_lt hp, hq.trans_le hm.2⟩
    have hv := (he p hi).comp hψ.tendsto_atTop
    rw [cutoff, ite_eq_right hp.not_gt, ite_eq_left hp] at hv
    exact (zero_ne_one (tendsto_nhds_unique hv (h.below hh hx (Ioo_subset_Icc_self hi) hq))).elim
  · exact hl.symm
  obtain ⟨p, hp, hq⟩ := exists_between hl
  have hi : p ∈ Ioo a b := ⟨hm.1.trans_lt hp, hq.trans_le hr.2⟩
  have hv := (he p hi).comp hψ.tendsto_atTop
  rw [cutoff, ite_eq_left hq] at hv
  exact (one_ne_zero (tendsto_nhds_unique hv (h.above hh hx (Ioo_subset_Icc_self hi) hp))).elim

theorem curves (F : ℝ → ℝ) :
    PriceCurve w d (Ioo a b) F ↔ ∃ r ∈ Icc a b, ∃ v ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ Ioo a b, F p = cutoff r v p := by
  constructor
  · rintro ⟨φ, hφ, he⟩
    obtain ⟨l, u, hy⟩ := h.compact
    obtain ⟨r, _, ψ, hψ, hx⟩ := isCompact_Icc.tendsto_subseq (x := Y ∘ φ) (fun _ => hy _)
    have hm := hφ.comp hψ
    let v := if r ∈ Ioo a b then F r else 0
    have hv : v ∈ Icc (0 : ℝ) 1 := by
      unfold v
      split
      · next hi =>
        exact isClosed_Icc.mem_of_tendsto (he _ hi)
          (Eventually.of_forall fun i => fraction_mem h.weights.nonneg _ (φ i))
      exact left_mem_Icc.mpr zero_le_one
    refine ⟨r, h.along hm hx, v, hv, fun p hp => ?_⟩
    have hl := (he p hp).comp hψ.tendsto_atTop
    rcases lt_trichotomy p r with hh | hh | hh
    · rw [cutoff, ite_eq_left hh]
      exact tendsto_nhds_unique hl (h.below hm hx (Ioo_subset_Icc_self hp) hh)
    · subst p
      simp [cutoff, v, hp]
    rw [cutoff, ite_eq_right hh.not_gt, ite_eq_left hh]
    exact tendsto_nhds_unique hl (h.above hm hx (Ioo_subset_Icc_self hp) hh)
  rintro ⟨r, hr, v, hv, hF⟩
  obtain ⟨φ, hφ, _, he⟩ := h.realize hr hv
  exact ⟨φ, hφ, fun p hp => (hF _ hp).symm ▸ he p hp⟩


/-- If the finite reports lie strictly inside their limiting range,
decisions at both endpoints are fixed from the first report. -/
theorem all_prices (hl : ∀ p ≤ a, ∀ i, d p i) (hu : ∀ p ≥ b, ∀ i, ¬d p i) (F : ℝ → ℝ) :
    PriceCurve w d univ F ↔ (∀ p ≤ a, F p = 1) ∧ (∀ p ≥ b, F p = 0) ∧
      ∃ r ∈ Icc a b, ∃ v ∈ Icc (0 : ℝ) 1, ∀ p ∈ Ioo a b, F p = cutoff r v p := by
  have ha (p) (hp : p ≤ a) : Tendsto (fraction w (d p)) atTop (𝓝 1) := by
    refine (h.weights.mean_const 1).congr fun n => ?_
    simp only [fraction, hl p hp, ite_true]
  have hb (p) (hp : b ≤ p) : Tendsto (fraction w (d p)) atTop (𝓝 0) := by
    refine (h.weights.mean_const 0).congr fun n => ?_
    simp only [fraction, hu p hp, ite_false]
  rw [← h.curves F]
  constructor
  · rintro ⟨φ, hφ, he⟩
    exact ⟨fun p hp => tendsto_nhds_unique (he p trivial) ((ha p hp).comp hφ.tendsto_atTop),
      fun p hp => tendsto_nhds_unique (he p trivial) ((hb p hp).comp hφ.tendsto_atTop),
      φ, hφ, fun p _ => he p trivial⟩
  rintro ⟨hl', hu', φ, hφ, he⟩
  refine ⟨φ, hφ, fun p _ => ?_⟩
  rcases le_or_gt p a with hp | hp
  · rw [hl' p hp]
    exact (ha p hp).comp hφ.tendsto_atTop
  rcases le_or_gt b p with hq | hq
  · rw [hu' p hq]
    exact (hb p hq).comp hφ.tendsto_atTop
  exact he p ⟨hp, hq⟩

omit h in
theorem of_blocks (hw : Weights w) (hb : ∀ i, w i ≤ 1)
    (hc : ∃ l u, ∀ i, Y i ∈ Icc l u) (hr : ∀ r, MapClusterPt r atTop Y ↔ r ∈ Icc a b)
    (hh : ∀ {φ : ℕ → ℕ} {r : ℝ}, StrictMono φ → Tendsto (Y ∘ φ) atTop (𝓝 r) →
      ∃ A : Blocks, A.finish = φ ∧ A.Dominates w ∧ A.Near Y r) :
    TracksPrices w Y (fun p i => p < Y i) a b := by
  refine ⟨hw, hb, hc, hr, ?_, ?_⟩
  · intro φ p r hφ he _ hl
    obtain ⟨A, rfl, hd, hn⟩ := hh hφ he
    exact hd.decision hn (P := fun x => p < x) (lt_mem_nhds hl)
  intro φ p r hφ he _ hl
  obtain ⟨A, rfl, hd, hn⟩ := hh hφ he
  exact hd.off ((hn.eventually (P := fun x => x < p) (gt_mem_nhds hl)).mono
    fun _ hj i hi => (hj i (Ico_subset_Icc_self hi)).not_gt)

end TracksPrices
end Rati.Learning.Occupation
