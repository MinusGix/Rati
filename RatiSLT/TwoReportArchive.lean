/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportHistory
import RatiSLT.RetainedTransfer

/-!
# What an arbitrary fixed two-action question retains

With no quadratic coefficient the question can be simulated from
one action. With no linear coefficient it is invariant under
symmetrizing the population. These reductions cover arbitrary
randomized tables, even ones constant in the population.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {Q : Question}
    {D : Type*} [MetricSpace D] {F : Population → D} {μ ν : Population} {k : ℕ}

/-- Ask the table about two identical copies of one action. -/
def diagonal (Q : Question) : Channel (Row 1) Bool ℝ :=
  ⟨fun w => Q ![w 0, w 0]⟩

theorem diagonal_probability (hq : quadratic Q = 0) (z : ℝ) (μ : Population) :
    ((records 1 z).population μ).bind (diagonal Q).kernel = yes Q z μ := by
  have he (w : Row 1) : diagonal Q w true =
      constant Q + linear Q * DiscountProbe.sign (w 0) := by
    unfold quadratic at hq
    change Q ![w 0, w 0] true = _
    cases h : w 0 <;> norm_num [constant, linear, DiscountProbe.sign] <;> linarith
  have hc (t : ℝ) : ((choice t).iid 1).expect (fun w => diagonal Q w true) =
      constant Q + linear Q * tanh t ^ 1 := by
    simp_rw [he]
    rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul, ProbDist.iid,
      ProbDist.expect_pi_eval (fun _ : Fin 1 => choice t) 0 DiscountProbe.sign, expect_sign,
      pow_one]
  apply prob_ext
  rw [probability, hq, zero_mul, add_zero]
  change ((records 1 z).average (μ : Measure Signal)).expect (fun w => diagonal Q w true) = _
  rw [average_expect]
  change (∫ x, ((choice (z * x.val)).iid 1).expect _ ∂(μ : Measure Signal)) = _
  simp_rw [hc]
  rw [integral_add (integrable_const _) ((linked_integrable z 1 μ).const_mul _),
    integral_const_mul]
  simp [linkedMoment]

theorem diagonal_archive (hq : quadratic Q = 0) :
    retained L (Schedule.individual ⟨fun _ => 1, N, d⟩) (fun _ => diagonal Q) =
      accumulated (survey L d Q) := by
  unfold survey
  simp only [retained, Schedule.individual, diagonal_probability hq]

theorem symmetric_archive (hl : linear Q = 0) (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (d : ℕ → ℝ) (n : ℕ) (μ : Population) :
    (archive L d Q n).law (oddMix μ μ) = (archive L d Q n).law μ := by
  have he (i : ℕ) : yes Q (d i) (oddMix μ μ) = yes Q (d i) μ := by
    apply prob_ext
    rw [probability, probability, hl, zero_mul, zero_mul, symmetric_even_link (by decide : Even 2)]
  rw [archive_law]
  simp only [accumulated, survey, he]

private theorem odd_transfer (hs : Vanishing (design N d)) (hq : quadratic Q = 0)
    (he : ∀ k, Odd k → Cumulative L d k → moment k μ = moment k ν) :
    UniformAC (A := History (Outputs N Y))
      (fun n => (archive L d Q n).law μ) (fun n => (archive L d Q n).law ν) := by
  let T : Schedule := ⟨fun _ => 1, N, d⟩
  have ht : Vanishing T := ⟨hs.positive, hs.limit⟩
  have ha (j : ℕ) (_ : 0 < j) (hj : RetainedOrder T L j) : moment j μ = moment j ν := by
    rcases Nat.even_or_odd j with he' | ho'
    · apply False.elim
      apply hj
      unfold linkWeight
      simp [T, width_even he']
    exact he j ho' ((fixed_order_iff (m := 1) hs (width_odd ho').le).mp hj)
  have h := retained_transfers (S := T) (L := L) (b := fun _ => diagonal Q) ht μ ν
    fun j => ha _ j.property.1 j.property.2
  rw [diagonal_archive hq] at h
  exact h

private theorem even_transfer (hs : Vanishing (design N d)) (hl : linear Q = 0)
    (he : ∀ k, Even k → 0 < k → Cumulative L d k → moment k μ = moment k ν) :
    UniformAC (A := History (Outputs N Y))
      (fun n => (archive L d Q n).law μ) (fun n => (archive L d Q n).law ν) := by
  have ha (j : ℕ) (hj : 0 < j) (ht : RetainedOrder (design N d) L j) :
      moment j (oddMix μ μ) = moment j (oddMix ν ν) := by
    rcases Nat.even_or_odd j with he' | ho'
    · rw [symmetric_even_moment he', symmetric_even_moment he']
      exact he j he' hj ((cumulative_iff hs).mp ht)
    rw [symmetric_odd_moment ho', symmetric_odd_moment ho']
  intro ε hε
  obtain ⟨C, hc, hu⟩ := retained_transfers (S := design N d) (L := L)
    (b := fun _ => Q) hs (oddMix μ μ) (oddMix ν ν)
    (fun j => ha _ j.property.1 j.property.2) ε hε
  refine ⟨C, hc, fun n E => ?_⟩
  dsimp only
  rw [← symmetric_archive hl L d n μ, ← symmetric_archive hl L d n ν]
  exact hu n E

theorem recorded_actions (hs : Vanishing (design N d)) :
    ActionArchive (archive L d Q) (Recorded L d Q) := by
  refine ⟨fun k _ ha => signal_estimate_moment (S := design N d) (b := fun _ => Q)
    (L := L) (fun _ _ hn => recorded_gap hs ha hn), ?_⟩
  intro μ ν he
  by_cases hl : linear Q = 0
  · by_cases hq : quadratic Q = 0
    · have eq (i : ℕ) : yes Q (d i) μ = yes Q (d i) ν := by
        apply prob_ext
        rw [probability, probability, hl, hq]
        ring
      intro ε hε
      refine ⟨1, zero_le_one, fun n E => ?_⟩
      simp only [archive_law, accumulated, survey, eq, one_mul]
      exact le_add_of_nonneg_right hε.le
    exact even_transfer hs hl fun j hj hp ha =>
      he ⟨j, hp, ha, by rwa [Visible, ite_eq_left hj]⟩
  by_cases hq : quadratic Q = 0
  · exact odd_transfer hs hq fun j hj ha =>
      he ⟨j, hj.pos, ha, by rwa [Visible, ite_eq_right (Nat.not_even_iff_odd.mpr hj)]⟩
  have hm : mixed Q := ⟨hl, hq⟩
  exact ((hm.covers (L := L) hs).actions hs).transfer μ ν fun j =>
    he ⟨j.val, j.property.1, (cumulative_iff hs).mp j.property.2, hm.visible j.val⟩

theorem recorded_archive (hs : Vanishing (design N d)) :
    MomentArchive (archive L d Q) (Recorded L d Q) :=
  (recorded_actions hs).moments

theorem archive_iff (hs : Vanishing (design N d)) (hf : Continuous F) :
    Estimable (accumulated (survey L d Q)) F ↔ FromMoments (Recorded L d Q) F :=
  (recorded_archive hs).estimable_iff hf

theorem gate_with_history (hs : Vanishing (design N d)) (hf : Continuous F) :
    WithHistory L (design N d).individual F ↔
      Estimable (accumulated (survey L d (Channel.ofDet gate))) F :=
  (gate_mixed.covers hs).feedback_iff hs hf

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
