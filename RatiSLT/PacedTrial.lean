/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeRestart
import Rati.Learning.ClockChange

/-! # A second clock during a feedback trial

A second predictable plan G specifies the desired clock increments.
Truncation makes the estimate valid at all nodes of the tree, even
when comparability of the clocks only holds along a particular path.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Filter Set BinaryEvidence Trials Tube Real
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
  {n i j k : ℕ} {C B : ℝ} {E : Events}
variable {K L ε a : ℝ} {f : ℝ → ℝ} {G J : ProbePlan}

def paced (H G : ProbePlan) (L : ℝ) : ProbePlan :=
  ⟨fun n b => √(min (G.pick n b ^ 2) (L * H.pick n b ^ 2))⟩

theorem paced_sq (H G : ProbePlan) (hl : 0 ≤ L) (b : Row n) :
    (H.paced G L).pick n b ^ 2 = min (G.pick n b ^ 2) (L * H.pick n b ^ 2) :=
  sq_sqrt (le_min (sq_nonneg _) (mul_nonneg hl (sq_nonneg _)))

theorem paced_le (H G : ProbePlan) (hl : 0 ≤ L) (b : Row n) :
    (H.paced G L).info n b ≤ L * H.info n b := by
  induction n with
  | zero => simp [info, strength]
  | succ n ih =>
    obtain ⟨⟨c, b⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective b
    change (H.paced G L).info (n + 1) (follow b c) ≤ L * H.info (n + 1) (follow b c)
    rw [info_follow, info_follow, mul_add, paced_sq _ _ hl]
    exact add_le_add (ih b) (min_le_right _ _)

def pacedTrial (H G : ProbePlan) (E : Events) (C : ℝ) (f : ℝ → ℝ)
    (K L a : ℝ) (j : ℕ) : Weight :=
  let J := H.onTrial E C ((2 * (K * L) + 4) * a) j
  fun n b => pacedValue f K L a (J.residual 0 n b) (J.info n b) ((J.paced G L).info n b)

theorem paced_idle {b : Row n} (hl : 0 ≤ L) (h : (H.current E C n b).label ≠ j + 1) :
    Inactive (H.pacedTrial G E C f K L a j) n b := by
  have hp : (H.onTrial E C ((2 * (K * L) + 4) * a) j).pick n b = 0 := by
    rw [trial_pick, ite_eq_right]
    exact fun hh => h hh.1.1
  intro c
  simp only [pacedTrial, residual_follow, info_follow, paced_sq _ _ hl, hp, scoreTerm, zero_mul,
    zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, min_eq_right (sq_nonneg _), add_zero]

theorem paced_separate (H G : ProbePlan) (E : Events) (C : ℝ) (f : ℝ → ℝ)
    (K : ℝ) (hl : 0 ≤ L) (a : ℝ) :
    Separate (H.pacedTrial G E C f K L a) := by
  intro i j hij n b
  by_cases hi : (H.current E C n b).label = i + 1
  · exact Or.inr (paced_idle hl fun hj => hij (Nat.succ.inj (hi.symm.trans hj)))
  exact Or.inl (paced_idle hl hi)

theorem paced_potential (H G : ProbePlan) (E : Events) (C : ℝ) (hf : Curve K f)
    (hl : 0 ≤ L) (ha : 1 ≤ a) (j : ℕ) :
    Potential (H.pacedTrial G E C f K L a j) := by
  let J := H.onTrial E C ((2 * (K * L) + 4) * a) j
  refine ⟨fun _ _ => mul_nonneg (exp_pos _).le (bump_nonneg _), fun n b => ?_⟩
  have he : (2 * (K * L) + 4) * |a * J.pick n b| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (zero_lt_one.trans_le ha), ← mul_assoc]
    exact H.trial_size E C _ j b
  have hv : |(J.paced G L).pick n b ^ 2| ≤ L * J.pick n b ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), paced_sq _ _ hl]
    exact min_le_right _ _
  simpa only [pacedTrial, children, residual_follow, info_follow, scoreTerm, sign, ite_true,
    ite_false, Bool.false_eq_true, mul_zero, tanh_zero, sub_zero, mul_one, mul_neg,
    ← sub_eq_add_neg] using hf.paced_pair hl ha he hv (J.residual 0 n b) (J.info n b)
      ((J.paced G L).info n b)

theorem paced_bound (H G : ProbePlan) (E : Events) (hc : 0 ≤ C) (f : ℝ → ℝ)
    (K L a : ℝ) (j : ℕ) (b : Row n) :
    H.pacedTrial G E C f K L a j n b ≤ exp (penalty (K * L) * a ^ 2 * (C + 1)) := by
  unfold pacedTrial pacedValue
  refine (mul_le_of_le_one_right (exp_pos _).le (bump_le _)).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_left (H.trial_budget E hc _ j b).cap
    (mul_nonneg (penalty_nonneg _) (sq_nonneg _))

theorem paced_clock (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hs : Start (fun m => H.timePath X m ω) (triggered E X ω) C (H.schedule E C X ω) i j)
    (hd : ∀ m ≥ i, |H.pick m (history X m ω)| ≤ 1 ∧ B * |H.pick m (history X m ω)| ≤ 1 / 4)
    (hg : ∀ m ≥ i, G.pick m (history X m ω) ^ 2 ≤ L * H.pick m (history X m ω) ^ 2)
    (hi : i ≤ n) (hn : H.timePath X n ω ≤ H.timePath X i ω + C) :
    ((H.onTrial E C B j).paced G L).info n (history X n ω) =
      G.timePath X n ω - G.timePath X i ω := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [sub_self]
    have hu := (H.onTrial E C B j).paced_le G hl (history X i ω)
    rw [(H.trial_budget E hc B j _).wait (show (H.stamp E C i (history X i ω)).label ≤ j from
      hs.2.1.le), mul_zero] at hu
    exact le_antisymm hu (strength_nonneg _)
  | succ n hi ih =>
    have hu := (H.time_mono X ω (Nat.le_succ n)).trans hn
    have he := (H.scheduled E C X ω).during (H.time_mono X ω) hs hi hu
    rw [schedule_step] at he
    have hp : H.active E C B j n (history X n ω) := ⟨he, hd n hi⟩
    rw [history_succ, info_follow, ih hu, paced_sq _ _ hl, trial_pick, ite_eq_left hp,
      min_eq_left (hg n hi), time_succ]
    ring

theorem paced_path (hc : 0 ≤ C) (hl : 0 ≤ L) (ha : 0 < a)
    (hs : Start (fun m => H.timePath X m ω) (triggered E X ω) C (H.schedule E C X ω) i j)
    (hd : ∀ m ≥ i, |H.pick m (history X m ω)| ≤ 1 ∧
      (2 * (K * L) + 4) * a * |H.pick m (history X m ω)| ≤ 1 / 4)
    (hg : ∀ m ≥ i, G.pick m (history X m ω) ^ 2 ≤ L * H.pick m (history X m ω) ^ 2)
    (he : ∀ n, 0 < H.pacedTrial G E C f K L a j n (history X n ω))
    (hi : i ≤ n) (hn : H.timePath X n ω ≤ H.timePath X i ω + C) :
    |H.scorePath 0 X n ω - H.scorePath 0 X i ω -
      f (G.timePath X n ω - G.timePath X i ω)| < 1 / a := by
  rw [← (trial_values hc hs hd hi hn).2, ← paced_clock hc hl hs hd hg hi hn]
  exact paced_inside ha (he n)

end Rati.SLT.DiscountProbe.ProbePlan
