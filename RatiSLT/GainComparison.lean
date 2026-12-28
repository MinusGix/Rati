/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RootOdds
import RatiSLT.EntropyLimit

/-! # The empirical gain in units of the square-root odds

Compare a fixed target share with the largest difference obtainable
from the entire sample, allowing both prior odds to move.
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

def priceUnit (D : Design) (V : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  rootOdds (cutoffWidth D V n) p

def decisionGap (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) (u : Ω → ℝ) :=
  weightedMean P u (signalReport D Y R S 0 n) - weightedMean P u (fullReport D Y R S p n)

def rewardDistance (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  reportTV P (signalReport D Y R S 0 n) (fullReport D Y R S p n)

theorem priceUnit_pos (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hp : 0 < p) :
    ∀ᶠ n in atTop, 0 < priceUnit D V p n := by
  filter_upwards [cutoff_valid ht h (S := fun _ => 1) (Eventually.of_forall fun _ => zero_le_one)]
    with n hi
  exact rootOdds_pos hi.1.1 hp

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem tv_comparison (hp : 0 < p) :
    PriceComparison atTop (priceUnit D (adjustedAtom D R S) p) (rewardDistance P D Y R S p)
      (gainScale D R S p) (gainWeight D R S p) (fun m => bestGain (gainCurve p m)) := by
  have hg := reward_tradeoff hx hd ht h hs hp
  exact ⟨priceUnit_pos ht h hp, hg.pos, hg.parameter, rootOdds_profile ht h hs hp,
    hg.tv, hg.family.continuous_bestGain, fun _ hm => hg.family.bestGain_pos hm⟩

theorem rule_comparison (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hU : Tendsto (fun n => decisionGap P D Y R S p n (U n) / gainScale D R S p n -
      gainCurve p (gainWeight D R S p n) b) atTop (𝓝 0)) :
    PriceComparison atTop (priceUnit D (adjustedAtom D R S) p)
      (fun n => decisionGap P D Y R S p n (U n))
      (gainScale D R S p) (gainWeight D R S p) (fun m => gainCurve p m b) := by
  have hg := reward_tradeoff hx hd ht h hs hp
  have hc : Continuous (fun m => gainCurve p m b) :=
    hg.family.continuous.comp (continuous_id.prodMk continuous_const)
  exact ⟨priceUnit_pos ht h hp, hg.pos, hg.parameter, rootOdds_profile ht h hs hp, hU,
    hc.continuousOn, fun _ hm =>
      (lt_min (deficit_pos hp hb) (entropy_pos hb)).trans_le (gain_floor hm p b)⟩

theorem cut_comparison (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1) :
    PriceComparison atTop (priceUnit D (adjustedAtom D R S) p)
      (fun n => decisionGap P D Y R S p n (gainCut D Y R S n b))
      (gainScale D R S p) (gainWeight D R S p) (fun m => gainCurve p m b) :=
  rule_comparison hx hd ht h hs hp hb (U := fun n => gainCut D Y R S n b)
    ((reward_tradeoff hx hd ht h hs hp).threshold (B := fun _ => b)
      (Eventually.of_forall fun _ => Ioo_subset_Icc_self hb)).2

theorem tv_price_limit (hp : 0 < p) (hk : 0 < k)
    (hl : Tendsto (fun n => S n / priceUnit D (adjustedAtom D R S) p n) atTop (𝓝 k)) :
    Tendsto (fun n => rewardDistance P D Y R S p n / priceUnit D (adjustedAtom D R S) p n) atTop
      (𝓝 (priceGain p k (bestShare (gainCurve p (priceWeight k))))) := by
  rw [priceGain_eq hk]
  exact (tv_comparison hx hd ht h hs hp).limit (priceWeight_mem hk)
    ((rootOdds_limit_iff ht h hs hp hk.le).mpr hl)

theorem cut_price_limit (hp : 0 < p) (hk : 0 < k) (hb : b ∈ Icc (0 : ℝ) 1)
    (hl : Tendsto (fun n => S n / priceUnit D (adjustedAtom D R S) p n) atTop (𝓝 k)) :
    Tendsto (fun n => decisionGap P D Y R S p n (gainCut D Y R S n b) /
      priceUnit D (adjustedAtom D R S) p n) atTop (𝓝 (priceGain p k b)) := by
  have hw : Tendsto (gainWeight D R S p) atTop (𝓝 (priceWeight k)) :=
    (rootOdds_limit_iff ht h hs hp hk.le).mpr hl
  have hz : Tendsto (fun n => rootMix (gainWeight D R S p n)) atTop (𝓝 (rootMix (priceWeight k))) :=
    (hw.mul (hw.const_sub 1)).sqrt
  have hu := (tv_comparison hx hd ht h hs hp).reference.add hz
  simp only [sub_add_cancel, zero_add] at hu
  rw [priceGain_eq hk]
  have hh := (gain_rule_limit hx hd ht h hs hp hb hw).div hu
    (rootMix_pos (priceWeight_mem hk)).ne'
  refine hh.congr' ?_
  filter_upwards [(reward_tradeoff hx hd ht h hs hp).pos] with n hn
  exact div_div_div_cancel_right₀ hn.ne' _ _

theorem tv_price_escape (hp : 0 < p) :
    Tendsto (fun n => rewardDistance P D Y R S p n / priceUnit D (adjustedAtom D R S) p n)
      atTop atTop ↔
      Tendsto (fun n => rootMix (gainWeight D R S p n)) atTop (𝓝 0) :=
  (tv_comparison hx hd ht h hs hp).escapes_iff

end Rati.SLT.DiscountProbe.Local
