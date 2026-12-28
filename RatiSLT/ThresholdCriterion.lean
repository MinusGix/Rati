/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdverseTail

/-! # Exactly when one score threshold works for every latent prior

Two explicit priors suffice to test feasibility. An optimal rule
for the first one must retain a central region. The second prior
forces an upper bound on its width. The two requirements meet
at the moderate deviation exponent.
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

def ThresholdGuarantee (P : Measure Ω) (D : Design)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (R : ℕ → ℝ) (p : ℝ) (U : ℕ → Ω → ℝ) : Prop :=
  (∀ᶠ n in atTop, Retention (U n)) ∧
  (∀ᶠ n in atTop, SingleThreshold (scorePosition D Y (atomSize D R) n) (U n)) ∧
  ∀ S : ℕ → ℝ, (∀ᶠ n in atTop, 0 ≤ S n) →
    Tendsto (atomSize D (adjustedAtom D R S)) atTop atTop → SaddleFloor P D Y R S p U

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hp : 0 < p)
include hx hd ht hv hp

theorem two_priors_necessary (hu : ∀ᶠ n in atTop, Retention (U n))
    (ho : ∀ᶠ n in atTop, SingleThreshold (scorePosition D Y (atomSize D R) n) (U n))
    (hf : SaddleFloor P D Y R (saddleOdds D R p) p U)
    (ha : SaddleFloor P D Y R (adverseOdds D R) p U) :
    FitsCutoff D R p := by
  intro c hc
  obtain ⟨d, hd', hd''⟩ := exists_between hc.2
  have hd₀ := hc.1.trans hd'
  have he := threshold_forced hx hd ht hv hp hu ho hf ⟨hd₀, hd''⟩
  have hc₀ := sq_pos_of_pos hc.1
  have hj : 0 < (p / 4) * d ^ 2 / c ^ 2 - p / 4 := by
    rw [sub_pos, lt_div_iff₀ hc₀]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hd' hc.1.le (by decide)) (by positivity)
  filter_upwards [adverse_constraint hx hd ht hv hp hu ha he hj] with n hn
  rw [add_sub_cancel, div_mul_eq_mul_div, lt_div_iff₀ hc₀] at hn
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hd₀)).mp
  linarith only [hn]

theorem safeCut_guarantee (hw : FitsCutoff D R p) :
    ThresholdGuarantee P D Y R p (safeCut D Y R p) := by
  have hm := (score_tracks hx hd (hv.window ht) id (Set.univ : Set ℝ)).measurable
  refine ⟨Eventually.of_forall fun n => Retention.below (hm n) _,
    Eventually.of_forall fun _ => SingleThreshold.below _ _, ?_⟩
  intro S hs hg c hc
  exact (safe_guarantee hx hd ht hg hs hp hw hc).mono fun _ hn => hn.1

theorem single_threshold_iff :
    (∃ U, ThresholdGuarantee P D Y R p U) ↔ FitsCutoff D R p := by
  refine ⟨?_, fun hw => ⟨_, safeCut_guarantee hx hd ht hv hp hw⟩⟩
  rintro ⟨U, hu, ho, hf⟩
  obtain ⟨hs, hk⟩ := saddleOdds_valid ht hv hp
  exact two_priors_necessary hx hd ht hv hp hu ho
    (hf _ hs (same_scale_of_price ht hv hp hs hk).1.grows)
    (hf _ (adverse_nonneg hv.grows) (adverse_growth ht hv.grows))

theorem single_threshold_iff_limit
    (hl : Tendsto (fun n => Real.log (atomSize D R n) / Real.log (time (D n)))
      atTop (𝓝 K)) :
    (∃ U, ThresholdGuarantee P D Y R p U) ↔ robustShare p ^ 2 * K ≤ p / 4 :=
  (single_threshold_iff hx hd ht hv hp).trans (FitsCutoff.iff_limit hp hl)

theorem fixed_threshold (hu : ∀ᶠ n in atTop,
    Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
    (hk : K * robustShare p ^ 2 < p / 4) :
    ThresholdGuarantee P D Y R p (referenceCut D Y R (robustShare p)) := by
  have hw := fits_of_bound hp hu hk.le
  obtain ⟨hm, ho, hf⟩ := safeCut_guarantee hx hd ht hv hp hw
  have he : ∀ᶠ n in atTop, safeCut D Y R p n = referenceCut D Y R (robustShare p) n := by
    filter_upwards [safeBudget_eq hv.grows hp hu hk] with n hn
    rw [safeCut, hn]
  refine ⟨(he.and hm).mono fun _ hn => hn.1 ▸ hn.2,
    (he.and ho).mono fun _ hn => hn.1 ▸ hn.2, ?_⟩
  intro S hs hg c hc
  filter_upwards [he, hf S hs hg c hc] with n hn hi
  rw [← hn]
  exact hi

end Rati.SLT.DiscountProbe.Local
