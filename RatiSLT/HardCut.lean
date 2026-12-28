/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GuardEquality
import RatiSLT.HighCut

/-! # A deterministic threshold for unknown latent odds

On rows with small latent odds any sequence approaching the robust
budget works. The inward bound on the threshold is only used on
the other rows. Both conditions involve known quantities alone.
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
variable {n : ℕ}
variable {K : ℝ} {A : ℕ → ℝ}

theorem hard_small (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hp : 0 < p) (hb : Tendsto A atTop (𝓝 (robustShare p))) (hc : c < leastGap p) :
    ∀ᶠ n in atTop, S n ≤ 1 / Real.log (time (D n)) →
      c < decisionGap P D Y R S p n (referenceCut D Y R (A n) n) / priceUnit D R p n := by
  obtain ⟨h, hr⟩ := clipped_adjusted ht hv hs
  have hh := moving_reference_comparison hx hd ht h (clippedOdds_nonneg hs D)
    hv hr hb hp (robustShare_mem hp)
  filter_upwards [hh.lower (fun _ hm => leastGap_le hp hm) hc] with n hn hi
  have he : clippedOdds D S n = S n := min_eq_left hi
  rw [decisionGap_congr he] at hn
  exact hn

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Tendsto (atomSize D (adjustedAtom D R S)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hK : 0 < K) (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
    (hp : 0 < p) (hb : Tendsto A atTop (𝓝 (robustShare p)))
    (ha : ∀ᶠ n in atTop, A n * Real.sqrt (2 * Real.log (atomSize D R n)) ≤
      inward (Real.sqrt (p / 2)) (time (D n)))
include hx hd ht hg hs hK hu hp hb ha

theorem hard_guarantee (hc : c < leastGap p) :
    ∀ᶠ n in atTop,
      c < decisionGap P D Y R S p n (referenceCut D Y R (A n) n) / priceUnit D R p n ∧
      decisionGap P D Y R S p n (referenceCut D Y R (A n) n) ≤ rewardDistance P D Y R S p n := by
  obtain ⟨hv, h⟩ := polynomial_atoms ht hg hs hu
  have hh := reward_tradeoff hx hd ht h hs hp
  have hm := (score_tracks hx hd (hv.window ht) id (Set.univ : Set ℝ)).measurable
  filter_upwards [hard_small hx hd ht hv hs hp hb hc,
    hard_high hx hd ht hg hs hK hu hp hb ha c, hh.first, hh.second] with n hl hr hf hg'
  exact ⟨(le_total (S n) (1 / Real.log (time (D n)))).elim hl hr,
    hf.le_tv hg' (Retention.below (hm n) _)⟩

theorem hard_sharp_iff :
    Tendsto (fun n => decisionGap P D Y R S p n (referenceCut D Y R (A n) n) /
      priceUnit D R p n) atTop (𝓝 (leastGap p)) ↔
    Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 (leastPrice p)) := by
  obtain ⟨hv, _⟩ := polynomial_atoms ht hg hs hu
  constructor
  · intro hlim
    have hg' := hard_high hx hd ht hg hs hK hu hp hb ha (leastGap p + 1)
    have hlow : ∀ᶠ n in atTop, S n ≤ 1 / Real.log (time (D n)) := by
      filter_upwards [hg', hlim.eventually (gt_mem_nhds (lt_add_one _))] with n hn hi
      exact le_of_not_gt fun he => hi.not_ge (hn he.le).le
    obtain ⟨h, hl⟩ := hv.adjusted hs (small_adjustment ht hv hs hlow)
    have hh := moving_reference_comparison hx hd ht h hs hv hl hb hp (robustShare_mem hp)
    rw [hh.sharp_iff (balancedWeight_spec hp).1 (fun _ hm => robust_eq_iff hp hm),
      ← leastPrice_weight hp, reference_limit_iff ht h hs hv hl hp (leastPrice_pos hp).le] at hlim
    exact hlim
  intro hk
  have hl := price_to_tv hx hd ht hg hs hK hu hp hk
  refine tendsto_order.mpr ⟨fun d hd' => ?_, fun d hd' => ?_⟩
  · exact (hard_guarantee hx hd ht hg hs hK hu hp hb ha hd').mono fun _ hi => hi.1
  filter_upwards [hl.eventually (gt_mem_nhds hd'), priceUnit_pos ht hv hp,
    hard_guarantee hx hd ht hg hs hK hu hp hb ha (leastGap_pos hp)] with n hi hn hh
  exact (div_le_div_of_nonneg_right hh.2 hn.le).trans_lt hi

end Rati.SLT.DiscountProbe.Local
