/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ReportCrossing
import RatiSLT.RewardPowerOrder
import RatiSLT.BinaryStream
import RatiSLT.BranchContrast
import RatiSLT.OddsRange

/-! # Failure of score ordering below the prior threshold

The sign of a difference of integrated shares produces two actual
action records in the wrong order. All nonnegative null odds give
the same witnesses because the denominators cancel.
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

section
variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {r s ρ : ℝ}

private theorem flip_invariant (hr : 0 ≤ r) (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hh : fullMoment r ρ p (likelihood d a) * fullMoment r ρ q (likelihood d b) <
      fullMoment r ρ q (likelihood d a) * fullMoment r ρ p (likelihood d b)) :
    fullMoment s ρ p (likelihood d a) * fullMoment s ρ q (likelihood d b) <
      fullMoment s ρ q (likelihood d a) * fullMoment s ρ p (likelihood d b) := by
  simp only [fullMoment, div_mul_div_comm] at hh ⊢
  rw [div_lt_div_iff_of_pos_right
    (mul_pos (mixed_evidence_pos hr hρ _ _) (mixed_evidence_pos hr hρ _ _))] at hh
  rwa [div_lt_div_iff_of_pos_right
    (mul_pos (mixed_evidence_pos hs hρ _ _) (mixed_evidence_pos hs hρ _ _))]

end

theorem reward_power_flip (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hp : 0 < p) (hpq : p < q) (hc : c ∈ Ioo (0 : ℝ) p) (hl : Tendsto S atTop (𝓝 c)) :
    ∀ᶠ n in atTop, ∃ a b : Fin n → Bool, |score (D n) 0 a| < |score (D n) 0 b| ∧
      ∀ r : ℝ, 0 ≤ r →
        fullMoment r (S n) p (likelihood (D n) a) * fullMoment r (S n) q (likelihood (D n) b) <
        fullMoment r (S n) q (likelihood (D n) a) * fullMoment r (S n) p (likelihood (D n) b) := by
  let V := adjustedAtom D R S
  have hm := (score_tracks hx hd (h.window ht) id (Set.univ : Set ℝ)).measurable
  have hh := reward_power_contrast hx hd ht h hs hp hpq hc.1 hl
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  have ht' := mul_pos (div_pos (sub_pos.mpr hc.2)
    (mul_pos (add_pos hp zero_lt_one) hc.1))
    (sub_pos.mpr (Real.rpow_lt_self_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (show 1 < p + 1 by linarith)))
  filter_upwards [hh.eventually (lt_mem_nhds ht'), (h.window ht).basic, hs, original_pos h hs,
    cutoff_valid ht h hs] with n hh' hn hi hr hw
  let G := eventScore D Y V n ((1 / 2) ^ 2)
  have hG : MeasurableSet G := measurableSet_le (hm n) measurable_const
  have he : massShare P (fullReport D Y R S p n) G < massShare P (fullReport D Y R S q n) G :=
    lt_of_not_ge fun he => hh'.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he)
      (Real.rpow_nonneg hw.1.1.le _))
  have hf := reward_weight (hx n) hr.le hi hp.le
  have hg := reward_weight (hx n) hr.le hi (hp.trans hpq).le
  obtain ⟨x, hx', y, hy, hh'⟩ := hf.cross_pair hg
    (fun x => (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _) hi hp hr.le).1)
    (fun x => (fullMoment_mem (continuous_likelihood _ _)
      (likelihood_pos _ _) hi (hp.trans hpq) hr.le).1) hG he
  have hz : scorePosition D Y (atomSize D V) n x < scorePosition D Y (atomSize D V) n y :=
    lt_of_le_of_lt hx' (lt_of_not_ge hy)
  unfold scorePosition statistic tilt at hz
  rw [div_lt_div_iff_of_pos_right (mul_pos zero_lt_two (Real.log_pos hn.1)), sq_lt_sq, abs_div,
    abs_div, div_lt_div_iff_of_pos_right (abs_pos.mpr (root_pos _).ne')] at hz
  exact ⟨_, _, hz, fun _ hv => flip_invariant hr.le hv hi hh'⟩

/-- Exact classification for a fixed pair of powers. The cutoff in
sample size works simultaneously for every choice of null odds. -/
theorem reward_power_order_iff (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hpq : p < q) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∀ᶠ n in atTop, ∀ r : ℝ, 0 ≤ r →
      ((∀ a b : Fin n → Bool, |score (D n) 0 a| ≤ |score (D n) 0 b| →
        fullMoment r ρ q (likelihood (D n) a) * fullMoment r ρ p (likelihood (D n) b) ≤
        fullMoment r ρ p (likelihood (D n) a) * fullMoment r ρ q (likelihood (D n) b)) ↔
      ρ = 0 ∨ p ≤ ρ) := by
  by_cases he : ρ = 0 ∨ p ≤ ρ
  · exact Eventually.of_forall fun _ _ hr =>
      ⟨fun _ => he, fun _ _ _ => (reward_pair_iff hr hp hpq he).mpr⟩
  let S : ℕ → ℝ := fun _ => ρ
  let Y := fun (n : ℕ) (i : Fin n) => BinaryEvidence.coord i
  have hx : ∀ n, IsProbeSample (BinaryEvidence.streamLaw 0) (D n) 0 (Y n) := by
    intro n
    refine ⟨fun i => ?_, BinaryEvidence.fair_sample.indep.precomp Fin.val_injective⟩
    rw [mul_zero]
    exact BinaryEvidence.fair_sample.measurePreserving i
  have ha : adjustedAtom D (adjustment D S) S = fun _ => 1 := by
    ext n
    exact div_self (adjustment_pos (S := S) (n := n) hρ D).ne'
  have hv : DominantAtom D (adjustedAtom D (adjustment D S) S) := by
    rw [ha]
    constructor
    · exact (Real.tendsto_sqrt_atTop.comp (time_top (n := id) ht)).congr fun n =>
        (mul_one (root (D n))).symm
    simpa only [atomSize, mul_one] using root_log_zero ht
  have hc : ρ ∈ Ioo 0 p :=
    ⟨hρ.lt_of_ne (Ne.symm (not_or.mp he).1), lt_of_not_ge (not_or.mp he).2⟩
  filter_upwards [reward_power_flip hx hd ht hv (Eventually.of_forall fun _ => hρ)
    hp hpq hc tendsto_const_nhds] with n hn r hr
  obtain ⟨a, b, hh, hflip⟩ := hn
  exact ⟨fun H => ((hflip r hr).not_ge (H a b hh.le)).elim, fun H => (he H).elim⟩

end Rati.SLT.DiscountProbe.Local
