/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ThresholdPrice

/-! # What a rule must retain at the least favorable prior

Attaining the guarantee fixes the limiting share. For a single
threshold this forces complete retention below every smaller budget.
Ties at the threshold may be resolved in any record-dependent way.
-/

noncomputable section
namespace Rati.Learning

/-- A rejected record can never have strictly lower score than a retained one.
At the boundary even arbitrary randomized tie breaking is allowed. -/
def SingleThreshold {Ω : Type*} (Z U : Ω → ℝ) : Prop :=
  ∀ x y, U x < 1 → 0 < U y → Z y ≤ Z x

theorem SingleThreshold.below {Ω : Type*} (Z : Ω → ℝ) (b : ℝ) :
    SingleThreshold Z (belowScore Z b) := by
  intro x y hx hy
  have hx' : b < Z x := lt_of_not_ge fun h => by simp [belowScore, h] at hx
  have hy' : Z y ≤ b := by_contra fun h => by simp [belowScore, h] at hy
  exact hy'.trans hx'.le

open MeasureTheory

theorem SingleThreshold.force {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f Z U : Ω → ℝ} {b : ℝ} (h : SingleThreshold Z U) (hz : Measurable Z)
    (hf : SamplingWeight P f) (hu : Retention U)
    (he : weightedMean P (belowScore Z b) f < weightedMean P U f) :
    ∀ x, Z x ≤ b → U x = 1 := by
  intro x hx
  by_contra hn
  apply he.not_ge
  apply hf.mono hu (Retention.below hz _)
  intro y
  rcases le_or_gt (U y) 0 with hy | hy
  · exact hy.trans ((Retention.below hz b).unit y).1
  have hh := (h x y (lt_of_le_of_ne (hu.unit x).2 hn) hy).trans hx
  simpa only [belowScore, Set.indicator_of_mem (show y ∈ {w | Z w ≤ b} from hh)] using
    (hu.unit y).2

end Rati.Learning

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
variable {n : ℕ}
variable {K : ℝ} {A : ℕ → ℝ}

def SaddleFloor (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (U : ℕ → Ω → ℝ) : Prop :=
  ∀ c < leastGap p, ∀ᶠ n in atTop,
    c < decisionGap P D Y R S p n (U n) / priceUnit D R p n

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hp : 0 < p)
include hx hd ht hv hp

theorem saddle_share (hu : ∀ᶠ n in atTop, Retention (U n))
    (hf : SaddleFloor P D Y R (saddleOdds D R p) p U) :
    Tendsto (fun n => weightedMean P (U n) (signalReport D Y R (saddleOdds D R p) 0 n))
      atTop (𝓝 (robustShare p)) := by
  obtain ⟨hs, hk⟩ := saddleOdds_valid ht hv hp
  obtain ⟨h, hl⟩ := same_scale_of_price ht hv hp hs hk
  have he := least_optimal_iff hx hd ht h hs hv hl hp hk hu
  have ha := he.mp (tendsto_order.mpr ⟨hf, fun d hd' => by
    filter_upwards [least_upper hx hd ht h hs hv hl hp hd' hk, hu, priceUnit_pos ht hv hp]
      with n hn hi h₁
    exact (div_le_div_of_nonneg_right (le_abs_self _) h₁.le).trans_lt (hn _ hi)⟩)
  have hr := (reference_gain hx hd ht h hs hv hl hp (robustShare_mem hp)).1
  have hm := (score_tracks hx hd (hv.window ht) id (Set.univ : Set ℝ)).measurable
  have hh := SamplingWeight.tendsto_of_distance (reward_tradeoff hx hd ht h hs hp).first hu
    (V := referenceCut D Y R (robustShare p))
    (Eventually.of_forall fun n => Retention.below (hm n) _) ha
    (B := fun _ => robustShare p) (by simpa only [sub_self] using hr.sub_const (robustShare p))
  simpa only [sub_add_cancel, zero_add] using hh.add_const (robustShare p)

theorem threshold_forced (hu : ∀ᶠ n in atTop, Retention (U n))
    (ho : ∀ᶠ n in atTop, SingleThreshold (scorePosition D Y (atomSize D R) n) (U n))
    (hf : SaddleFloor P D Y R (saddleOdds D R p) p U) (hc : c ∈ Ioo 0 (robustShare p)) :
    ∀ᶠ n in atTop, ∀ ω, scorePosition D Y (atomSize D R) n ω ≤ c ^ 2 → U n ω = 1 := by
  obtain ⟨hs, hk⟩ := saddleOdds_valid ht hv hp
  obtain ⟨h, hl⟩ := same_scale_of_price ht hv hp hs hk
  have hh := (reference_gain hx hd ht h hs hv hl hp ⟨hc.1, hc.2.trans (robustShare_mem hp).2⟩).1
  have he := hh.eventually_lt (saddle_share hx hd ht hv hp hu hf) hc.2
  have hm := (score_tracks hx hd (hv.window ht) id (Set.univ : Set ℝ)).measurable
  filter_upwards [he, hu, ho, (reward_tradeoff hx hd ht h hs hp).first] with n hn hi hr hw
  exact hr.force (hm n) hw hi hn

end Rati.SLT.DiscountProbe.Local
