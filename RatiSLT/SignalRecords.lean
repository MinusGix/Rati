/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalWeights

/-! # Transferring record decisions to the observable signal -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom

theorem signal_retention (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p)
    {ε : ℝ} (he : 0 < ε) :
    let V := adjustedAtom D R S
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      |weightedMean P u (signalReport D Y R S p n) -
        weightedMean P u (momentReport D Y V p n)| < ε := by
  intro V
  have hh := signal_leading hx hd ht h hs hp (hs.mono fun _ hi => adjusted_eq hi R D)
  have hm := hh.1.uniform (direct_leading hx hd ht h hp) hh.2 he
  filter_upwards [hm, hs, h.positive, cutoff_valid ht h hs] with n hn hs' hv hw u hu
  have hr : 0 < R n := (adjusted_eq hs' R D) ▸ mul_pos hv (adjustment_pos hs' _)
  have hq := div_pos hr hw.2.2
  have he' : signalWeight D Y R V S p n =
      fun ω => R n / signalScale D V S n * signalReport D Y R S p n ω := by
    ext ω
    rw [signalWeight, div_mul_eq_mul_div]
  have h₃ := hn u hu
  rw [he', weightedMean_scale P u _ hq.ne'] at h₃
  unfold directWeight at h₃
  rw [weightedMean_scale P u _ hv.ne'] at h₃
  exact h₃

theorem signal_events (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p)
    {ε : ℝ} (he : 0 < ε) :
    let V := adjustedAtom D R S
    ∀ᶠ n in atTop, ∀ G : Set Ω, MeasurableSet G →
      |massShare P (signalReport D Y R S p n) G - massShare P (momentReport D Y V p n) G| < ε := by
  intro V
  filter_upwards [signal_retention hx hd ht h hs hp he] with n hn G hG
  rw [massShare_eq P _ hG, massShare_eq P _ hG]
  exact hn _ (Retention.event hG)

theorem signal_score_law (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p) :
    let V := adjustedAtom D R S
    PowerCDF atTop (fun n x => massShare P (signalReport D Y R S p n) (eventScore D Y V n x))
      ((p + 1) / 2) := by
  intro V
  have hm := (score_tracks hx hd (h.window ht) id (Set.univ : Set ℝ)).measurable
  refine PowerCDF.of_massShare (X := scorePosition D Y (atomSize D V)) (by positivity) ?_ ?_
  · filter_upwards [original_pos h hs, hs] with n hr hi
    have hh := signal_weight (hx n) hr.le hi hp
    exact ⟨hh.finite, ae_of_all _ hh.nonneg, hh.pos⟩
  intro x hx'
  have hv := (score_distribution hx hd ht h hp).interior x hx'
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [signal_events hx hd ht h hs hp (half_pos he),
    Metric.tendsto_nhds.mp hv _ (half_pos he)] with n hn hh
  have hi := hn (eventScore D Y V n x) (measurableSet_le (hm n) measurable_const)
  rw [Real.dist_eq] at hh ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hi hh).trans_eq (add_halves _))

private theorem change_share {a b z v : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) :
    |((1 - z) * a + z * b) - ((1 - v) * a + v * b)| ≤ |z - v| := by
  rw [show (1 - z) * a + z * b - ((1 - v) * a + v * b) = (z - v) * (b - a) by ring,
    abs_mul]
  have hh : |b - a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
  exact mul_le_of_le_one_right (abs_nonneg _) hh

/-- The fraction of risk missed by the signal determines the weights
for predicting the reward share of any retention rule. -/
theorem signal_reward_link (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      let z := signalGap P D Y R S p n
      |weightedMean P u (fullReport D Y R S p n) -
        ((1 - z) * weightedMean P u (signalReport D Y R S p n) +
          z * weightedMean P u (signalReport D Y R S 0 n))| < ε := by
  have he' := half_pos (half_pos he)
  filter_upwards [hs, original_pos h hs, (h.window ht).basic,
    full_retention hx hd ht h hs hp (half_pos he),
    signal_retention hx hd ht h hs hp.le he', signal_retention hx hd ht h hs le_rfl he',
    Metric.tendsto_nhds.mp (signal_gap_profile hx hd ht h hs hp) _ he']
    with n hi hr hn h₁ h₂ h₃ h₄ u hu
  rw [Real.dist_eq, sub_zero] at h₄
  have hm := mix_close (combinedShare_mem (zero_lt_one.trans hn.2.1) hi hp)
    (h₂ u hu) (h₃ u hu)
  have hv := (change_share ((signal_weight (hx n) hr.le hi hp.le).mem hu)
    ((signal_weight (hx n) hr.le hi le_rfl).mem hu)).trans_lt h₄
  have hh := (abs_sub_le _ _ _).trans_lt ((add_lt_add hv hm).trans_eq (add_halves _))
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (h₁ u hu) hh).trans_eq (add_halves _))

/-- A single interior score threshold identifies the moving gap from
the reward-weighted law, without requiring a limiting value. -/
theorem recover_gap (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    (hx' : x ∈ Ioo (0 : ℝ) 1) :
    let G := fun n => eventScore D Y (adjustedAtom D R S) n x
    Tendsto (fun n =>
      (massShare P (fullReport D Y R S p n) (G n) - x ^ ((p + 1) / 2)) /
        (√x - x ^ ((p + 1) / 2)) - signalGap P D Y R S p n) atTop (𝓝 0) := by
  intro G
  have h₁ : 0 < √x - x ^ ((p + 1) / 2) := by
    rw [sub_pos, Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_gt hx'.1 hx'.2 (by linarith)
  let J := atomPrecision D (adjustedAtom D R S)
  have h₂ : Tendsto (fun n => massShare P (fullReport D Y R S p n) (G n) -
      combinedCDF (J n) (S n) p x) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [full_score hx hd ht h hs hp he] with n hn
    rw [Real.dist_eq, sub_zero]
    exact hn _
  have hh := (h₂.div_const (√x - x ^ ((p + 1) / 2))).sub (signal_gap_profile hx hd ht h hs hp)
  rw [zero_div, sub_zero] at hh
  refine hh.congr fun n => ?_
  simp only [combinedCDF, powerCDF, clipUnit_eq (Ioo_subset_Icc_self hx'), ← Real.sqrt_eq_rpow, J]
  field_simp
  ring

end Rati.SLT.DiscountProbe.Local
