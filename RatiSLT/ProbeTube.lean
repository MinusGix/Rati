/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TubeShift
import Rati.Learning.LogEpoch
import RatiSLT.BinaryPotential
import RatiSLT.ProbeMixture
import RatiSLT.ProbeBlock

/-! # Recurrent score paths on disjoint information blocks

Scale the score increment by r and the information increment by r².
Every fixed Lipschitz path from zero can be followed up to a fixed
positive tolerance infinitely often. The experiments may pause.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Tube Real LogEpoch
variable {K a ε : ℝ} {f : ℝ → ℝ} {k : ℕ}

def tube (H : ProbePlan) (f : ℝ → ℝ) (K a r : ℝ) : Weight :=
  fun n b => value f K a r (H.residual 0 n b) (H.info n b)

theorem tube_idle {b : Row n} (h : H.pick n b = 0) : Inactive (H.tube f K a r) n b := by
  intro c
  simp [tube, residual_follow, info_follow, h, scoreTerm]

theorem tube_entry (H : ProbePlan) (hf : Curve K f) (a r : ℝ) (b : Row 0) :
    H.tube f K a r 0 b = 1 := by
  simpa only [tube, residual, score, info, strength, Finset.univ_eq_empty, Finset.sum_empty] using
    hf.entry a r

theorem tube_potential (hb : H.Bounded) (hf : Curve K f) (ha : 1 ≤ a)
    (hr : 0 < r) (hs : 4 * (2 * K + 4) * a ≤ r) :
    Potential (H.tube f K a r) := by
  refine ⟨fun _ _ => value_nonneg _ _ _ _ _ _, fun n b => ?_⟩
  simpa only [tube, children, residual_follow, info_follow, scoreTerm, sign, ite_true, ite_false,
    Bool.false_eq_true, mul_zero, Real.tanh_zero, sub_zero, mul_one, mul_neg, ← sub_eq_add_neg]
    using hf.pair ha hr hs (hb n b) (H.residual 0 n b) (H.info n b)

def trial (H : ProbePlan) (f : ℝ → ℝ) (K a : ℝ) (j : ℕ) :=
  (H.block (start j) (start (j + 1))).tube f K a (start j)

theorem trial_idle {b : Row n} (h : H.clock n b ∉ Ico (start j) (start (j + 1))) :
    Inactive (H.trial f K a j) n b := by
  apply tube_idle
  rw [block_pick, ite_eq_right]
  exact h

theorem trial_separate (H : ProbePlan) (f : ℝ → ℝ) (K : ℝ) (A : ℕ → ℝ) :
    Separate (fun j => H.trial f K (A j) j) := by
  intro i j hij n b
  by_cases hi : H.clock n b ∈ Ico (start i) (start (i + 1))
  · right
    apply trial_idle
    intro hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hi.2.not_ge ((start_strict.monotone (Nat.succ_le_of_lt h)).trans hj.1)
    exact hj.2.not_ge ((start_strict.monotone (Nat.succ_le_of_lt h)).trans hi.1)
  exact Or.inl (trial_idle hi)

theorem trial_upper (hb : H.Bounded) (f : ℝ → ℝ) (K a : ℝ) (j n : ℕ) (b : Row n) :
    H.trial f K a j n b ≤ exp (penalty K * a ^ 2) := by
  apply value_le (zero_lt_two.trans_le (start_ge j))
  refine (hb.block_upper (start_strict (Nat.lt_succ_self j)) b).trans ?_
  rw [start_sq]
  linarith only [start_ge j]

theorem trial_path (hp : 0 < a)
    (h : ∀ n, 0 < H.trial f K a j n (history X n ω))
    (hi : Hit (fun n => H.timePath X n ω) (start j) i)
    (hk : Hit (fun n => H.timePath X n ω) (start (j + 1)) k)
    (hin : i ≤ n) (hnk : n ≤ k) :
    |(H.scorePath 0 X n ω - H.scorePath 0 X i ω) / start j -
      f ((H.timePath X n ω - H.timePath X i ω) / start j ^ 2)| < 1 / a := by
  have he := inside hp (h n)
  have hu := block_prefix (start_strict (Nat.lt_succ_self j)) hi hk n
  dsimp only at hu
  rw [min_eq_left hnk, max_eq_right hin] at hu
  rw [← hu.1, ← hu.2]
  exact he

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_trial (hx : Follows P H 0 X) (hb : H.Bounded) (hf : Curve K f)
    {A : ℕ → ℝ} (ha : ∀ᶠ j in atTop, 1 ≤ A j ∧ 4 * (2 * K + 4) * A j ≤ start j)
    (hd : ¬Summable fun j => (exp (penalty K * A j ^ 2) + 1)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∀ n, 0 < H.trial f K (A j) j n (history X n ω) := by
  refine potential_recurrence (D := H.law 0) hx (H.coherent 0) H.fairTree
    (H.trial_separate f K A) ?_ (fun j => le_add_of_nonneg_left (exp_pos _).le) hd
  filter_upwards [ha] with j hj
  exact ⟨tube_potential (hb.block _ _) hf hj.1 (zero_lt_two.trans_le (start_ge _)) hj.2,
    tube_entry _ hf _ _, fun n b => (trial_upper hb _ _ _ j n b).trans_lt (lt_add_one _)⟩

theorem Follows.ae_tube (hx : Follows P H 0 X) (hb : H.Bounded) (hf : Curve K f) (ha : 1 ≤ a) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∀ n, 0 < H.trial f K a j n (history X n ω) := by
  apply hx.ae_trial hb hf (A := fun _ => a)
  · exact (start_top.eventually (eventually_ge_atTop _)).mono fun _ hj => ⟨ha, hj⟩
  rw [summable_const_iff]
  exact ne_of_gt (by positivity)

end Rati.SLT.DiscountProbe.ProbePlan
