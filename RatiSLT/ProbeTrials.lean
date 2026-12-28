/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriggeredIntervals
import RatiSLT.ProbeBlock

/-! # Probes activated by a recurrent event

Mark the parent node with its current trial. Each restricted plan uses
only probes on one trial, dropping individual steps larger than its
permitted size. The bound on information holds on the entire tree.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Filter Set BinaryEvidence Trials Tube Real
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
  {n i j k : ℕ} {C B : ℝ} {E : Events}

/-- State just before testing whether to start the next trial. -/
def stamp (H : ProbePlan) (E : Events) (C : ℝ) : (n : ℕ) → Row n → Trials.State
  | 0, _ => ⟨0, 0⟩
  | n + 1, a =>
    (stamp H E C n (Fin.init a)).update C (H.clock n (Fin.init a)) (E n (Fin.init a))

def current (H : ProbePlan) (E : Events) (C : ℝ) (n : ℕ) (a : Row n) :=
  (H.stamp E C n a).update C (H.clock n a) (E n a)

theorem stamp_follow (H : ProbePlan) (E : Events) (C : ℝ) (a : Row n) (b : Bool) :
    H.stamp E C (n + 1) (follow a b) = H.current E C n a := by
  simp only [stamp, follow, Fin.init_snoc, current]

def triggered (E : Events) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) := E i (history X i ω)

def schedule (H : ProbePlan) (E : Events) (C : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  H.stamp E C i (history X i ω)

theorem schedule_step (H : ProbePlan) (E : Events) (C : ℝ) (X : ℕ → Ω → Bool) (ω : Ω)
    (i : ℕ) : H.schedule E C X ω (i + 1) = H.current E C i (history X i ω) := by
  rw [schedule, history_succ, stamp_follow]

theorem scheduled (H : ProbePlan) (E : Events) (C : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :
    Schedule (fun n => H.timePath X n ω) (triggered E X ω) C (H.schedule E C X ω) :=
  ⟨fun i => H.schedule_step E C X ω i⟩

def active (H : ProbePlan) (E : Events) (C B : ℝ) (j n : ℕ) (a : Row n) :=
  (H.current E C n a).selected j (H.clock n a) ∧
    |H.pick n a| ≤ 1 ∧ B * |H.pick n a| ≤ 1 / 4

open Classical in
def onTrial (H : ProbePlan) (E : Events) (C B : ℝ) (j : ℕ) : ProbePlan :=
  ⟨fun n a => if H.active E C B j n a then H.pick n a else 0⟩

open Classical in
theorem trial_pick (H : ProbePlan) (E : Events) (C B : ℝ) (j : ℕ) (a : Row n) :
    (H.onTrial E C B j).pick n a = if H.active E C B j n a then H.pick n a else 0 := rfl

theorem trial_size (H : ProbePlan) (E : Events) (C B : ℝ) (j : ℕ) (a : Row n) :
    B * |(H.onTrial E C B j).pick n a| ≤ 1 / 4 := by
  rw [trial_pick]
  split
  · next h => exact h.2.2
  norm_num

theorem trial_budget (H : ProbePlan) (E : Events) (hc : 0 ≤ C) (B : ℝ) (j : ℕ) (a : Row n) :
    (H.stamp E C n a).Budget j C (H.clock n a) ((H.onTrial E C B j).info n a) := by
  induction n with
  | zero =>
    simpa only [stamp, info, strength, Finset.univ_eq_empty, Finset.sum_empty] using
      Trials.State.initial j hc (H.clock 0 a)
  | succ n ih =>
    obtain ⟨⟨b, a⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective a
    change (H.stamp E C (n + 1) (follow a b)).Budget j C (H.clock (n + 1) (follow a b))
      ((H.onTrial E C B j).info (n + 1) (follow a b))
    rw [stamp_follow, clock_follow, info_follow, trial_pick]
    have hh := (ih a).open_interval (E n a)
    split
    · next h =>
      exact hh.spend h.1 (by simpa using pow_le_pow_left₀ (abs_nonneg _) h.2.1 2)
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact hh.idle (le_add_of_nonneg_right (sq_nonneg _))

theorem trial_wait (H : ProbePlan) {a : Row n}
    (he : (H.stamp E C n a).label ≤ j) (B : ℝ) :
    (H.onTrial E C B j).residual 0 n a = 0 := by
  induction n with
  | zero => simp [residual, score]
  | succ n ih =>
    obtain ⟨⟨b, a⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective a
    change (H.stamp E C (n + 1) (follow a b)).label ≤ j at he
    change (H.onTrial E C B j).residual 0 (n + 1) (follow a b) = _
    rw [stamp_follow] at he
    have hl := ((H.stamp E C n a).next_label C (H.clock n a) (E n a)).trans he
    have hh : ¬H.active E C B j n a :=
      fun h => (Nat.not_succ_le_self j) (h.1.1.symm.le.trans he)
    rw [residual_follow, ih hl, trial_pick, ite_eq_right hh]
    simp [scoreTerm]

theorem trial_values (hc : 0 ≤ C) (hs : Start (fun m => H.timePath X m ω)
    (triggered E X ω) C (H.schedule E C X ω) i j)
    (hd : ∀ m ≥ i, |H.pick m (history X m ω)| ≤ 1 ∧ B * |H.pick m (history X m ω)| ≤ 1 / 4)
    (hi : i ≤ n) (hn : H.timePath X n ω ≤ H.timePath X i ω + C) :
    (H.onTrial E C B j).info n (history X n ω) = H.timePath X n ω - H.timePath X i ω ∧
    (H.onTrial E C B j).scorePath 0 X n ω = H.scorePath 0 X n ω - H.scorePath 0 X i ω := by
  induction n, hi using Nat.le_induction with
  | base =>
    rw [sub_self, sub_self]
    have hl : (H.stamp E C i (history X i ω)).label ≤ j := hs.2.1.le
    exact ⟨(H.trial_budget E hc B j _).wait hl, H.trial_wait hl B⟩
  | succ n hi ih =>
    have hu := (H.time_mono X ω (Nat.le_succ n)).trans hn
    have he := (H.scheduled E C X ω).during (H.time_mono X ω) hs hi hu
    rw [schedule_step] at he
    have hp : H.active E C B j n (history X n ω) := ⟨he, hd n hi⟩
    constructor
    · rw [history_succ, info_follow, trial_pick, ite_eq_left hp, (ih hu).1, time_succ]
      ring
    rw [score_succ, score_succ H, trial_pick, ite_eq_left hp, (ih hu).2]
    ring

end Rati.SLT.DiscountProbe.ProbePlan
