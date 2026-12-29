/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationRecovery

/-! # Testing populations with one long record

Project the scaled average sign to the signal interval. The
estimator is uniformly consistent when per-person information
diverges. Thus the limiting testing error for a population pair
equals that of observing the signal itself.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule}

def clipSignal (z : ℝ) : Signal := projIcc (-1) 1 (by norm_num) z

theorem clipSignal_dist (z : ℝ) (x : Signal) : dist (clipSignal z) x ≤ |z - x.val| := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |max (-1) (min 1 z) - x.val| ≤ _
  have hx := abs_le.mp (signal_bound x)
  rcases le_total z (-1) with hl | hl
  · rw [min_eq_right (by linarith : z ≤ 1), max_eq_left hl, abs_of_nonpos (by linarith)]
    exact le_trans (by linarith) (neg_le_abs _)
  rcases le_total 1 z with hu | hu
  · rw [min_eq_left hu, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1), abs_of_nonneg (by linarith)]
    exact le_trans (by linarith) (le_abs_self _)
  rw [min_eq_right hu, max_eq_right hl]

def signalEstimate (d : ℝ) (w : Row m) :=
  clipSignal (ProbDist.sampleAverage (scaledSign d) w)

theorem signal_risk (hm : 0 < m) (hd : 0 < d) (x : Signal) :
    ((records m d).law x).expect (fun w => dist (signalEstimate d w) x ^ 2) ≤
      (info m d)⁻¹ + (d ^ 2) ^ 2 := by
  have h := (choice (d * x.val)).sample_mse (scaledSign d) hm x.val
  rw [scaledSign_mean, scaledSign_second, div_eq_mul_inv, ← mul_inv_rev, ← info] at h
  refine le_trans (ProbDist.expect_mono _ fun w => ?_) (le_trans h (add_le_add le_rfl
    (sq_le_sq.mpr ((response_bias hd x).trans (le_abs_self _)))))
  exact sq_le_sq.mpr ((abs_of_nonneg dist_nonneg).trans_le (clipSignal_dist _ _))

abbrev Schedule.signalLaw (S : Schedule) : Sequence Signal (fun i => Row (S.m i)) :=
  fun i => (records (S.m i) (S.d i)).law

def Informative (S : Schedule) := Tendsto (fun i => info (S.m i) (S.d i)) atTop atTop

theorem signal_uniform (hs : Vanishing S) (h : Informative S) :
    Uniform S.signalLaw id (fun i => signalEstimate (S.d i)) := by
  have ht : Tendsto (fun i => (info (S.m i) (S.d i))⁻¹ + (S.d i ^ 2) ^ 2)
      atTop (𝓝 0) := by
    simpa using h.inv_tendsto_atTop.add ((hs.limit.pow 2).pow 2)
  intro ε hε δ hδ
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hδ (sq_pos_of_pos hε))),
    h.eventually (eventually_gt_atTop 0), hs.positive] with i hi hi' hd x
  have hm : 0 < S.m i := Nat.pos_of_ne_zero fun he => by simp [info, he] at hi'
  have hb := (S.signalLaw i x).chance_sq (fun w => dist (signalEstimate (S.d i) w) x) hε
  simp only [abs_of_nonneg dist_nonneg] at hb
  exact le_of_mul_le_mul_right ((hb.trans (signal_risk hm hd x)).trans hi.le) (sq_pos_of_pos hε)

theorem one_person_limit (hs : Vanishing S) (h : Informative S) (μ ν : Population) :
    Tendsto (fun i => 1 - tvDist ((records (S.m i) (S.d i)).population μ)
      ((records (S.m i) (S.d i)).population ν)) atTop
      (𝓝 (((μ : Measure Signal) ⊓ (ν : Measure Signal)).real univ)) :=
  recovered_overlap (Q := fun i => records (S.m i) (S.d i)) (signal_uniform hs h).consistent μ ν

/-- Even one person suffices for mutually singular populations
when their signal can be learned. -/
theorem Informative.separates (hi : Informative S) (hs : Vanishing S)
    (hN : ∀ᶠ i in atTop, 0 < S.N i) (h : (μ : Measure Signal) ⟂ₘ (ν : Measure Signal)) :
    Separated S μ ν := by
  have ht := recovered_singular (Q := fun i => records (S.m i) (S.d i))
    (signal_uniform hs hi).consistent h
  have hu := ht.sqrt.mul_const (√2)
  rw [sqrt_zero, zero_mul] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => sub_nonneg.mpr (tvDist_le_one _ _)) ?_ hu
  filter_upwards [hN] with i hn
  unfold Schedule.experiments
  refine (ProbDist.overlap_le_affinity _ _).trans ?_
  rw [bhattacharyya_iid]
  exact (pow_le_of_le_one (bhattacharyya_nonneg _ _) (bhattacharyya_le_one _ _) hn.ne').trans
    (ProbDist.affinity_overlap _ _)

end Rati.SLT.DiscountProbe.FreshPanel
