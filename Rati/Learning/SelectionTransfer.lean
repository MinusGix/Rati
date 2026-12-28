/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionAgreement

/-! # Transferring the selected mean to nearby rules

The forward implication uses a second moment for the loss. It
allows arbitrary dependence of loss, evidence and chosen odds,
including arbitrarily small or large evidence.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V R S : Ω → ℝ} {b C x r s t : ℝ}

variable {W T : Ω → ℝ} {k : ℝ}

theorem share_upper (ht : 0 < t) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |t| * |share r t - share s t| ≤ |r - s| := by
  rw [abs_of_pos ht, share_distance ht hr hs, ← mul_assoc, ← mul_div_assoc]
  apply mul_le_of_le_one_left (abs_nonneg _)
  rw [div_le_one (by positivity)]
  exact mul_le_mul (le_add_of_nonneg_left hr) (le_add_of_nonneg_left hs) ht.le (by positivity)

private theorem young (hk : 0 < k) (ht : |t| ≤ 1) (v x : ℝ) :
    |(v - x) * t| ≤ (v ^ 2 + x ^ 2) / k + k * |t| := by
  rw [abs_mul, ← mul_le_mul_iff_right₀ hk, mul_add, mul_div_cancel₀ _ hk.ne']
  have hv := sq_nonneg (|v - x| - k * |t|)
  rw [sub_sq, sq_abs, mul_pow] at hv
  linarith only [hv, sq_nonneg (v + x), mul_le_mul_of_nonneg_left
    (show |t| ^ 2 ≤ |t| by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) ht)
    (sq_nonneg k), mul_nonneg (sq_nonneg k) (abs_nonneg t)]

omit [IsProbabilityMeasure P] in
theorem center (h : MeanWeight P V W) (x : ℝ) :
    Integrable (fun ω => (V ω - x) * W ω) P ∧
      (∫ ω, (V ω - x) * W ω ∂P) =
        (weightedMean P V W - x) * ∫ ω, W ω ∂P := by
  simp only [sub_mul]
  refine ⟨h.report.sub (h.weight.const_mul _), ?_⟩
  rw [integral_sub h.report (h.weight.const_mul _), integral_const_mul,
    weightedMean, div_mul_cancel₀ _ h.pos.ne']

theorem center_bound (hw : MeanWeight P V W) (hu : MeanWeight P V T)
    (hd : ∀ ω, |W ω - T ω| ≤ 1) (hv : Integrable (fun ω => V ω ^ 2) P)
    (hk : 0 < k) (x : ℝ) :
    |(weightedMean P V W - x) * (∫ ω, W ω ∂P) -
      (weightedMean P V T - x) * (∫ ω, T ω ∂P)| ≤
      ((∫ ω, V ω ^ 2 ∂P) + x ^ 2) / k + k * ∫ ω, |W ω - T ω| ∂P := by
  have hi : Integrable (fun ω => V ω ^ 2 + x ^ 2) P := hv.add (integrable_const _)
  have hj : Integrable (fun ω => |W ω - T ω|) P := (hw.weight.sub hu.weight).abs
  have he := norm_integral_le_of_norm_le ((hi.div_const k).add (hj.const_mul k))
    (f := fun ω => (V ω - x) * W ω - (V ω - x) * T ω) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, ← mul_sub]
      exact young hk (hd ω) _ _)
  simp only [Pi.add_apply, Real.norm_eq_abs] at he
  rw [integral_sub (center hw x).1 (center hu x).1, (center hw x).2, (center hu x).2,
    integral_add (hi.div_const k) (hj.const_mul k), integral_div,
    integral_add hv (integrable_const _),
    integral_const, probReal_univ, one_smul, integral_const_mul] at he
  exact he


variable {ι : Type*} {L : Filter ι}
  {A : ι → Type*} [∀ i, MeasurableSpace (A i)] {Q : (i : ι) → Measure (A i)}
  [∀ i, IsProbabilityMeasure (Q i)] {E U F G : (i : ι) → A i → ℝ} {D : ι → ℝ}

private def centered (Q : Measure Ω) (V W : Ω → ℝ) (x : ℝ) :=
  (weightedMean Q V W - x) * ∫ ω, W ω ∂Q

theorem transfer (hf : ∀ᶠ i in L, MeanWeight (Q i) (U i) (F i))
    (hg : ∀ᶠ i in L, MeanWeight (Q i) (U i) (G i))
    (hd : ∀ᶠ i in L, ∀ ω, |F i ω - G i ω| ≤ 1)
    (hk : 0 < k) (hm : ∀ᶠ i in L, k ≤ (∫ ω, F i ω ∂Q i) ∧ (∫ ω, G i ω ∂Q i) ≤ 1)
    (hv : ∀ᶠ i in L, Integrable (fun ω => U i ω ^ 2) (Q i) ∧
      (∫ ω, U i ω ^ 2 ∂Q i) ≤ C)
    (he : Tendsto (fun i => ∫ ω, |F i ω - G i ω| ∂Q i) L (𝓝 0))
    (ht : Tendsto (fun i => weightedMean (Q i) (U i) (G i)) L (𝓝 x)) :
    Tendsto (fun i => weightedMean (Q i) (U i) (F i)) L (𝓝 x) := by
  have hl : Tendsto (fun i => centered (Q i) (U i) (G i) x) L (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have h := (ht.sub_const x).abs
    rw [sub_self, abs_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h
    filter_upwards [hg, hm] with i hi hmi
    change |centered (Q i) (U i) (G i) x| ≤ _
    rw [centered, abs_mul, abs_of_pos hi.pos]
    exact mul_le_of_le_one_right (abs_nonneg _) hmi.2
  have hs : Tendsto (fun i => centered (Q i) (U i) (F i) x -
      centered (Q i) (U i) (G i) x) L (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨d, hd', hδ⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (((tendsto_const_nhds (x := C + x ^ 2)).div_atTop tendsto_id).eventually
        (gt_mem_nhds hε))).exists
    have hz := (he.const_mul d).const_add ((C + x ^ 2) / d)
    rw [mul_zero, add_zero] at hz
    filter_upwards [hf, hg, hd, hv, hz.eventually (gt_mem_nhds hδ)] with i hi hj hu hb he'
    rw [Real.dist_eq, sub_zero]
    exact (center_bound hi hj hu hb.1 hd' x).trans_lt
      ((add_le_add_left (div_le_div_of_nonneg_right (add_le_add_left hb.2 _) hd'.le) _).trans_lt
        he')
  have ha := (hs.add hl).abs
  rw [zero_add, abs_zero] at ha
  simp only [sub_add_cancel] at ha
  have hh := ha.div_const k
  rw [zero_div] at hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hm, hh.eventually (gt_mem_nhds hε)] with i hi he'
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ((le_div_iff₀ hk).mpr ?_) he'
  rw [centered, abs_mul, abs_of_pos (hk.trans_le hi.1)]
  exact mul_le_mul_of_nonneg_left hi.1 (abs_nonneg _)


private theorem floor_limit (h : TendstoInDistribution (fun i ω => (E i ω, U i ω)) L
      (fun ω => (H ω, V ω)) Q P)
    (m : Model P H V) (hm : ∀ᶠ i in L, Model (Q i) (E i) (U i)) (hc : 0 < C) :
    ∃ k > 0, ∀ᶠ i in L, k ≤ ∫ ω, floorShare (E i) C ω ∂Q i := by
  let g := fun p : ℝ × ℝ => share C (max 0 p.1)
  have hc' : Continuous g := by
    have ht : Continuous (fun p : ℝ × ℝ => max 0 p.1) := continuous_const.max continuous_fst
    exact ht.div (continuous_const.add ht)
      fun _ => (add_pos_of_pos_of_nonneg hc (le_max_left _ _)).ne'
  have hb (p) : g p ∈ Icc (0 : ℝ) 1 := by
    have hl : 0 ≤ max 0 p.1 := le_max_left _ _
    exact ⟨div_nonneg hl (by positivity),
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left hc.le)⟩
  have hd (p q) : dist (g p) (g q) ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [(hb p).1, (hb p).2, (hb q).1, (hb q).2]
  have hh : Tendsto (fun i => ∫ ω, g (E i ω, U i ω) ∂Q i) L
      (𝓝 (∫ ω, g (H ω, V ω) ∂P)) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ h.forall_aemeasurable
      h.aemeasurable_limit).mp h (BoundedContinuousFunction.mkOfBound ⟨g, hc'⟩ 1 hd)
  have he : 0 < ∫ ω, g (H ω, V ω) ∂P := by
    simpa only [g, fun ω => max_eq_right (m.evidence_pos ω).le, floorShare] using
      (m.problem hc.le).floor.pos
  obtain ⟨t, ht, ht'⟩ := exists_between he
  refine ⟨t, ht, ?_⟩
  filter_upwards [hm, hh.eventually (le_mem_nhds ht')] with i hi hu
  simpa only [g, fun ω => max_eq_right (hi.evidence_pos ω).le, floorShare, mem_Ici] using hu

theorem odds_transfer (h : TendstoInDistribution (fun i ω => (E i ω, U i ω)) L
      (fun ω => (H ω, V ω)) Q P)
    (m : Model P H V) (hm : ∀ᶠ i in L, Model (Q i) (E i) (U i))
    (hc : 0 < C)
    (hr : ∀ᶠ i in L, Admissible (F i) C) (hs : ∀ᶠ i in L, Admissible (G i) C)
    (hv : ∀ᶠ i in L, Integrable (fun ω => U i ω ^ 2) (Q i) ∧
      (∫ ω, U i ω ^ 2 ∂Q i) ≤ b)
    (he : Tendsto (fun i => ∫ ω, |F i ω - G i ω| ∂Q i) L (𝓝 0))
    (ht : Tendsto (fun i => weightedMean (Q i) (U i) (retention (E i) (G i))) L (𝓝 x)) :
    Tendsto (fun i => weightedMean (Q i) (U i) (retention (E i) (F i))) L (𝓝 x) := by
  obtain ⟨d, hd, hlow⟩ := floor_limit h m hm hc
  have hw := (hm.and hr).mono fun _ hi =>
    (hi.1.problem hc.le).weight (hi.2.meas hi.1) (hi.2.mem hi.1)
  have hw' := (hm.and hs).mono fun _ hi =>
    (hi.1.problem hc.le).weight (hi.2.meas hi.1) (hi.2.mem hi.1)
  have hu : ∀ᶠ i in L, ∀ ω, |retention (E i) (F i) ω - retention (E i) (G i) ω| ≤ 1 := by
    filter_upwards [hm, hr, hs] with i hi hr' hs' ω
    have h₁ := hr'.mem hi ω
    have h₂ := hs'.mem hi ω
    rw [abs_le]
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, ((hi.problem hc.le).floor_mem ω).1]
  refine transfer hw hw' hu hd ?_ hv ?_ ht
  · filter_upwards [hm, hr, hs, hw, hw', hlow] with i hi hr' hs' hf hg hl
    refine ⟨hl.trans (integral_mono (hi.problem hc.le).floor.weight hf.weight
      fun ω => (hr'.mem hi ω).1), ?_⟩
    have hh := integral_mono hg.weight (integrable_const (1 : ℝ)) (fun ω => (hs'.mem hi ω).2)
    rwa [integral_const, probReal_univ, one_smul] at hh
  refine weak_margin (C := 1) (B := fun i ω => |F i ω - G i ω|) h continuous_fst
    (ae_of_all _ m.evidence_pos) ?_ he
  filter_upwards [hm, hr, hs, hw, hw', hu] with i hi hr' hs' hf hg hu'
  refine ⟨(hf.weight.sub hg.weight).abs, (pair_bound hi ⟨hc.le, le_rfl⟩ hr' hs' x).1,
    fun ω => ⟨⟨abs_nonneg _, hu' ω⟩, ?_⟩⟩
  exact share_upper (hi.evidence_pos ω) (hr'.2 ω).1 (hs'.2 ω).1

end Rati.Learning.Selection
