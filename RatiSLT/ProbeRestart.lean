/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeTrials
import RatiSLT.ProbeTube
import RatiSLT.ProbePath

/-! # Tracking after a recurrent trigger

For any prescribed test of a finite history, on paths where the test
recurs, steps vanish and information diverges, the score can trace a
prescribed Lipschitz increment on any fixed information interval after
a successful test. The trial number is random and predictable.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Filter Set BinaryEvidence Trials Tube Real
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
  {n i j k : ℕ} {C B : ℝ} {E : Events}
variable {K ε a : ℝ} {f : ℝ → ℝ} {A : ℕ → ℝ}

def smallSteps (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :=
  Tendsto (fun n => |H.pick n (history X n ω)|) atTop (𝓝 0)

def restart (H : ProbePlan) (E : Events) (C : ℝ) (f : ℝ → ℝ) (K a : ℝ) (j : ℕ) :=
  (H.onTrial E C ((2 * K + 4) * a) j).tube f K a 1

theorem restart_idle {b : Row n} (h : (H.current E C n b).label ≠ j + 1) :
    Inactive (H.restart E C f K a j) n b := by
  apply tube_idle
  rw [trial_pick, ite_eq_right]
  exact fun hh => h hh.1.1

theorem restart_separate (H : ProbePlan) (E : Events) (C : ℝ) (f : ℝ → ℝ)
    (K : ℝ) (A : ℕ → ℝ) : Separate (fun j => H.restart E C f K (A j) j) := by
  intro i j hij n b
  by_cases hi : (H.current E C n b).label = i + 1
  · exact Or.inr (restart_idle fun hj => hij (Nat.succ.inj (hi.symm.trans hj)))
  exact Or.inl (restart_idle hi)

theorem restart_potential (H : ProbePlan) (E : Events) (C : ℝ) (hf : Curve K f)
    (ha : 1 ≤ a) (j : ℕ) : Potential (H.restart E C f K a j) := by
  let J := H.onTrial E C ((2 * K + 4) * a) j
  refine ⟨fun _ _ => value_nonneg _ _ _ _ _ _, fun n b => ?_⟩
  have he : (2 * K + 4) * |a * (J.pick n b / 1)| ≤ 1 / 4 := by
    rw [div_one, abs_mul, abs_of_pos (zero_lt_one.trans_le ha), ← mul_assoc]
    exact H.trial_size E C _ j b
  change 2 * J.tube f K a 1 n b ≤ children (J.tube f K a 1) n b
  simpa only [tube, children, residual_follow, info_follow, scoreTerm, sign, ite_true, ite_false,
    Bool.false_eq_true, mul_zero, tanh_zero, sub_zero, mul_one, mul_neg, ← sub_eq_add_neg]
    using hf.pair_of_step ha he (J.residual 0 n b) (J.info n b)

theorem restart_bound (H : ProbePlan) (E : Events) (hc : 0 ≤ C) (f : ℝ → ℝ)
    (K a : ℝ) (j : ℕ) (b : Row n) :
    H.restart E C f K a j n b ≤ exp (penalty K * a ^ 2 * (C + 1)) := by
  unfold restart tube value
  rw [one_pow, div_one]
  refine (mul_le_of_le_one_right (exp_pos _).le (bump_le _)).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (H.trial_budget E hc _ j b).cap
    (mul_nonneg (penalty_nonneg _) (sq_nonneg _))

theorem restart_path (hc : 0 ≤ C) (ha : 0 < a)
    (hs : Start (fun m => H.timePath X m ω) (triggered E X ω) C (H.schedule E C X ω) i j)
    (hd : ∀ m ≥ i, |H.pick m (history X m ω)| ≤ 1 ∧
      (2 * K + 4) * a * |H.pick m (history X m ω)| ≤ 1 / 4)
    (he : ∀ n, 0 < H.restart E C f K a j n (history X n ω))
    (hi : i ≤ n) (hn : H.timePath X n ω ≤ H.timePath X i ω + C) :
    |H.scorePath 0 X n ω - H.scorePath 0 X i ω -
      f (H.timePath X n ω - H.timePath X i ω)| < 1 / a := by
  have hu := inside ha (he n)
  have hh := trial_values hc hs hd hi hn
  rw [← hh.1, ← hh.2]
  simpa only [one_pow, div_one, scorePath] using hu

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_restarts (hx : Follows P H 0 X) (E : Events)
    (hc : 0 ≤ C) (hf : Curve K f) (ha : ∀ᶠ j in atTop, 1 ≤ A j)
    (hd : ¬Summable fun j => (exp (penalty K * A j ^ 2 * (C + 1)) + 1)⁻¹) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∀ n, 0 < H.restart E C f K (A j) j n (history X n ω) := by
  refine potential_recurrence (D := H.law 0) hx (H.coherent 0) H.fairTree
    (H.restart_separate E C f K A) ?_ (fun _ => le_add_of_nonneg_left (exp_pos _).le) hd
  filter_upwards [ha] with j hj
  exact ⟨H.restart_potential E C hf hj _, tube_entry _ hf _ _,
    fun n b => (H.restart_bound E hc f K _ j b).trans_lt (lt_add_one _)⟩

theorem Follows.ae_restart (hx : Follows P H 0 X) (E : Events)
    (hc : 0 ≤ C) (hf : Curve K f) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.smallSteps X ω → (∃ᶠ n in atTop, triggered E X ω n) →
      ∃ᶠ i in atTop, triggered E X ω i ∧ ∀ n ≥ i, H.timePath X n ω ≤ H.timePath X i ω + C →
        |H.scorePath 0 X n ω - H.scorePath 0 X i ω -
          f (H.timePath X n ω - H.timePath X i ω)| < ε := by
  let a := max 1 (1 / ε)
  have ha := le_max_left 1 (1 / ε)
  have hp : 0 < a := zero_lt_one.trans_le ha
  have hl : 1 / a ≤ ε := (div_le_iff₀' hp).mpr ((div_le_iff₀ hε).mp (le_max_right _ _))
  have he := hx.ae_restarts E hc hf (A := fun _ => a) (Eventually.of_forall fun _ => ha)
    (by rw [summable_const_iff]; exact ne_of_gt (by positivity))
  filter_upwards [he] with ω hh ht hd hr
  unfold smallSteps at hd
  have hu := hd.const_mul ((2 * K + 4) * a)
  rw [mul_zero] at hu
  obtain ⟨k, hk⟩ := eventually_atTop.mp ((hd.eventually (ge_mem_nhds zero_lt_one)).and
    (hu.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  have hs := (H.scheduled E C X ω).frequent ht hr hh
  refine (hs.and_eventually (eventually_ge_atTop k)).mono fun i hi => ?_
  obtain ⟨⟨j, hs', hj⟩, hik⟩ := hi
  exact ⟨hs'.1, fun n hn hn' => (restart_path hc hp hs'
    (fun m hm => hk m (hik.trans hm)) hj hn hn').trans_le hl⟩

end Rati.SLT.DiscountProbe.ProbePlan
