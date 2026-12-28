/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SaddleEquality
import RatiSLT.ReferenceCut

/-! # A single rule against all latent prior odds

The robust score cutoff needs only a reference null weight and the
power of the loss. The same least favorable sequence makes its
guaranteed gain sharp and bounds every other rule from above.
-/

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
variable {b k : ℝ} {U : ℕ → Ω → ℝ}

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs
variable (hv : DominantAtom D V)
    (hl : Tendsto (fun n => Real.log (atomSize D (adjustedAtom D R S) n) /
      Real.log (atomSize D V n)) atTop (𝓝 1))
include hv hl

theorem robust_guarantee (hp : 0 < p) (hc : c < leastGap p) :
    ∀ᶠ n in atTop,
      c < decisionGap P D Y R S p n (referenceCut D Y V (robustShare p) n) /
        priceUnit D V p n ∧
      decisionGap P D Y R S p n (referenceCut D Y V (robustShare p) n) ≤
        rewardDistance P D Y R S p n := by
  have hh := reference_comparison hx hd ht h hs hv hl hp (robustShare_mem hp)
  have hg := reward_tradeoff hx hd ht h hs hp
  have hm := (score_tracks hx hd (hv.window ht) id (Set.univ : Set ℝ)).measurable
  filter_upwards [hh.lower (fun _ hm => leastGap_le hp hm) hc,
    hg.first, hg.second] with n hn hf ha
  exact ⟨hn, hf.le_tv ha (Retention.below (hm n) _)⟩

theorem robust_sharp_iff (hp : 0 < p) :
    Tendsto (fun n => decisionGap P D Y R S p n (referenceCut D Y V (robustShare p) n) /
      priceUnit D V p n) atTop (𝓝 (leastGap p)) ↔
    Tendsto (fun n => S n / priceUnit D V p n) atTop (𝓝 (leastPrice p)) := by
  have hh := reference_comparison hx hd ht h hs hv hl hp (robustShare_mem hp)
  rw [hh.sharp_iff (balancedWeight_spec hp).1 (fun _ hm => robust_eq_iff hp hm),
    ← leastPrice_weight hp, reference_limit_iff ht h hs hv hl hp (leastPrice_pos hp).le]

theorem tv_sharp_iff (hp : 0 < p) :
    Tendsto (fun n => rewardDistance P D Y R S p n / priceUnit D V p n) atTop
      (𝓝 (leastGap p)) ↔ Tendsto (fun n => S n / priceUnit D V p n) atTop (𝓝 (leastPrice p)) := by
  have hh := reference_tv hx hd ht h hs hv hl hp
  rw [hh.sharp_iff (balancedWeight_spec hp).1 (fun _ hm => leastGap_best_iff hp hm),
    ← leastPrice_weight hp, reference_limit_iff ht h hs hv hl hp (leastPrice_pos hp).le]

theorem least_upper (hp : 0 < p) (hc : leastGap p < c)
    (hk : Tendsto (fun n => S n / priceUnit D V p n) atTop (𝓝 (leastPrice p))) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      |decisionGap P D Y R S p n u| / priceUnit D V p n < c := by
  have ht' := (tv_sharp_iff hx hd ht h hs hv hl hp).mpr hk
  have hh := reward_tradeoff hx hd ht h hs hp
  filter_upwards [ht'.eventually (gt_mem_nhds hc), priceUnit_pos ht hv hp,
    hh.first, hh.second] with n hn hi hf hg u hu
  exact (div_le_div_of_nonneg_right (hf.abs_le_tv hg hu) hi.le).trans_lt hn

/-- At the least favorable odds, the entire class of optimal rules is determined. -/
theorem least_optimal_iff (hp : 0 < p)
    (hk : Tendsto (fun n => S n / priceUnit D V p n) atTop (𝓝 (leastPrice p)))
    (hu : ∀ᶠ n in atTop, Retention (U n)) :
    Tendsto (fun n => decisionGap P D Y R S p n (U n) / priceUnit D V p n)
      atTop (𝓝 (leastGap p)) ↔
    Tendsto (fun n => weightedMean P (fun ω => |U n ω -
        referenceCut D Y V (robustShare p) n ω|) (signalReport D Y R S 0 n))
      atTop (𝓝 0) := by
  have hg := reward_tradeoff hx hd ht h hs hp
  have hh := reference_tv hx hd ht h hs hv hl hp
  have hc := (reference_limit_iff ht h hs hv hl hp (leastPrice_pos hp).le).mpr hk
  rw [leastPrice_weight hp] at hc
  have hm := (balancedWeight_spec hp).1
  have hr := hh.reference.add (hc.mul (hc.const_sub 1)).sqrt
  change Tendsto (fun i => _ + rootMix (gainWeight D R S p i)) atTop
    (𝓝 (0 + rootMix (balancedWeight p))) at hr
  simp only [sub_add_cancel, zero_add] at hr
  have hn := hg.family.continuous_bestGain _ (Ioo_subset_Icc_self hm) |>.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc, hg.parameter⟩)
  rw [leastGap_eq hp] at hn
  have hf := (score_tracks hx hd (hv.window ht) id (Set.univ : Set ℝ)).measurable
  exact hg.equal_gain_iff hh.ref_pos hr (rootMix_pos hm) hn hu
    (V := referenceCut D Y V (robustShare p))
    (Eventually.of_forall fun n => Retention.below (hf n) _)
    ((robust_sharp_iff hx hd ht h hs hv hl hp).mpr hk)

end Rati.SLT.DiscountProbe.Local
