/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeVariance
import RatiSLT.BinaryWager

/-! # Repeated attempts to follow a curve at any signal

Bet on the contrast inside a moving interval. Blocks are disjoint
in the comparison clock, even if the design depends on the bets'
earlier outcomes. The width of the interval may decrease from one
block to the next.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open Tube LogEpoch
variable {J G : ProbePlan} {C K R a b ε δ : ℝ} {f : ℝ → ℝ} {k : ℕ}

def attempt (H : ProbePlan) (u : ℝ) (G J : ProbePlan) (f : ℝ → ℝ) (R a : ℝ) (j : ℕ) :
    Weight := fun n w =>
  value f R a (start j) (H.contrast u (J.restrictTo (start j) (start (j + 1)) G) n w)
    ((J.block (start j) (start (j + 1))).info n w)

theorem attempt_idle {w : Row n} (h : J.clock n w ∉ Ico (start j) (start (j + 1))) :
    Inactive (H.attempt u G J f R a j) n w := by
  intro b
  change ¬(start j ≤ J.clock n w ∧ J.clock n w < start (j + 1)) at h
  simp only [attempt, contrast_follow, info_follow, block_pick, restrictTo,
    ite_eq_right h, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]

theorem attempt_entry (H G J : ProbePlan) (u : ℝ) (hf : Curve K f) (R a : ℝ)
    (j : ℕ) (w : Row 0) : H.attempt u G J f R a j 0 w = 1 := by
  simp [attempt, contrast, info, strength, value, hf.zero, bump_zero]

theorem attempt_separate (H G J : ProbePlan) (u : ℝ) (f : ℝ → ℝ) (R : ℝ) (A : ℕ → ℝ) :
    Separate (fun j => H.attempt u G J f R (A j) j) := by
  intro i j hij n w
  by_cases hi : J.clock n w ∈ Ico (start i) (start (i + 1))
  · right
    apply attempt_idle
    intro hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.2.not_ge ((start_strict.monotone (Nat.succ_le_of_lt h)).trans hj.1)
    exact hj.2.not_ge ((start_strict.monotone (Nat.succ_le_of_lt h)).trans hi.1)
  exact Or.inl (attempt_idle hi)

theorem attempt_le (hb : J.Bounded) (H G : ProbePlan) (u : ℝ) (f : ℝ → ℝ)
    (R a : ℝ) (j n : ℕ) (w : Row n) :
    H.attempt u G J f R a j n w ≤ exp (penalty R * a ^ 2) := by
  apply value_le (zero_lt_two.trans_le (start_ge j))
  refine (hb.block_upper (start_strict (Nat.lt_succ_self j)) w).trans ?_
  rw [start_sq]
  linarith only [start_ge j]

theorem ContrastClock.potential (hc : ContrastClock G J C)
    (hb : H.Bounded) (hu : |u| ≤ 1) (hf : Curve K f)
    (ha : 1 ≤ a) (hs : 4 * (2 * motionRate C K + 4) * a ≤ start j) :
    WeightedPotential (fun n w => H.law u n w) (H.attempt u G J f (motionRate C K) a j) := by
  refine ⟨fun _ _ => value_nonneg _ _ _ _ _ _, fun n w => ?_⟩
  rw [forecast, children]
  by_cases hi : J.clock n w ∈ Ico (start j) (start (j + 1))
  · simp only [attempt, contrast_follow, info_follow, block_pick, restrictTo,
      ite_eq_left (show start j ≤ J.clock n w ∧ J.clock n w < start (j + 1) from hi),
      law_follow, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hc.advance hb hu hf ha (zero_lt_two.trans_le (start_ge j))
      hs w _ _) (H.law_pos _ _).le
  rw [attempt_idle hi true, attempt_idle hi false, ← add_mul, (H.coherent u).split]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_attempt (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1)
    (hc : ContrastClock G J C) (hf : Curve K f) {A : ℕ → ℝ}
    (ha : ∀ᶠ j in atTop, 1 ≤ A j ∧ 4 * (2 * motionRate C K + 4) * A j ≤ start j)
    (hd : ¬Summable fun j => (exp (penalty (motionRate C K) * A j ^ 2) + 1)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∀ n,
      0 < H.attempt u G J f (motionRate C K) (A j) j n (history X n ω) := by
  refine weighted_recurrence (D := H.law u) hx (H.coherent u) (fun _ _ => H.law_pos _ _)
    (H.attempt_separate G J u f _ A) ?_ (fun j => le_add_of_nonneg_left (exp_pos _).le) hd
  filter_upwards [ha] with j hj
  exact ⟨hc.potential hb hu hf hj.1 hj.2, attempt_entry H G J u hf _ _ _,
    fun n w => (attempt_le hc.bounded H G u f _ _ j n w).trans_lt (lt_add_one _)⟩

theorem Follows.ae_contrast_tube (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1)
    (hc : ContrastClock G J C) (hf : Curve K f) (ha : 1 ≤ a) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∀ n,
      0 < H.attempt u G J f (motionRate C K) a j n (history X n ω) := by
  apply hx.ae_attempt hb hu hc hf (A := fun _ => a)
  · exact (start_top.eventually (eventually_ge_atTop _)).mono fun _ hj => ⟨ha, hj⟩
  rw [summable_const_iff]
  exact ne_of_gt (by positivity)

end Rati.SLT.DiscountProbe.ProbePlan
