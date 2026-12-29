/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.ResidualGap
import Rati.Learning.ForecastFinite
import RatiSLTExamples.ExclusionStorage

/-!
# A memory reversal at the half-power threshold

Below or at the threshold, six labels retain all values. Above it,
one label retains every reliable decision but no bounded alphabet
retains all values. The exact condition there is growth to infinity
at any speed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Exclusion
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan
open Channel JointOverlap Forecast
open scoped Topology

variable {Θ : Type} [Fintype Θ] [Nontrivial Θ] [DecidableEq Θ] {k : ℕ}
  {t : Row k → Θ} {α : ℝ}

omit [Fintype Θ] in
theorem distinct (t : Row k → Θ) (a : Row k) :
    ∃ i j, amplitude t a i ≠ amplitude t a j := by
  obtain ⟨i, e⟩ := exists_ne (t a)
  exact ⟨i, t a, by norm_num [amplitude, questionBit, e]⟩

theorem active (α : ℝ) : ∃ᶠ m in atTop, decay α (m + 1) ≠ 0 :=
  (Eventually.of_forall (fun m : ℕ => (show 0 < decay α (m + 1) by
    unfold decay; positivity).ne')).frequently

theorem finite_power (h : 1 / 2 < α) (s : Stream) : ¬ (powerPlan α).Growing coord s :=
  mt (power_growing_iff α coord s).mp h.not_ge

omit [Fintype Θ] in
theorem weak_choices [Finite Θ] (h : 1 / 2 < α) (t : Row k → Θ) :
    Retains (records (powerPlan α) t) (fun n => Channel.ofDet (fun _ : Row n => ())) :=
  followup_one start (amplitude t) (power_bounded (by linarith)) (finite_power h)

theorem no_atoms (h : 1 / 2 < α) (t : Row k → Θ) {π : ProbDist Θ ℝ} (p : ∀ i, 0 < π i)
    (z : Θ) {A : Type} [Countable A] (C : A → ProbDist Θ ℝ) :
    let H := plans (powerPlan α) t
    ∀ᵐ s ∂(H z).actionLaw 1, ∀ a, limitPosterior π H (fun _ => 1) z (p z) s ≠ C a := by
  intro H
  filter_upwards [outside start (power_bounded (show 0 ≤ α by linarith)) (finite_power h)
    (active α) (amplitude t) p z C] with s hs
  obtain ⟨i, j, e⟩ := distinct t (history coord k s)
  exact hs i j e

theorem weak_gap (h : 1 / 2 < α) (t : Row k → Θ) (M : Type) [Fintype M] [Nonempty M] :
    let K := records (powerPlan α) t
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ G : Channel (Row n) M ℝ,
      ε ≤ (G.comp (K n)).deficiency (K n) :=
  residual_gap start (power_bounded (show 0 ≤ α by linarith)) (finite_power h)
    (active α) ⟨_, distinct t (fun _ => false)⟩

variable {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]

theorem weak_values (h : 1 / 2 < α) (t : Row k → Θ) :
    (∃ G : ∀ n, Channel (Row n) (D n) ℝ, RetainsValues (records (powerPlan α) t) G) ↔
      Tendsto (fun n => Fintype.card (D n)) atTop atTop :=
  residual_growth start (power_bounded (show 0 ≤ α by linarith)) (finite_power h)
    (active α) ⟨_, distinct t (fun _ => false)⟩

theorem strong_values (h : α ∈ Icc (0 : ℝ) (1 / 2)) (a : Function.Surjective t)
    (q : missesPairs t) :
    (∃ G : ∀ n, Channel (Row n) (D n) ℝ, RetainsValues (records (powerPlan α) t) G) ↔
      ∀ᶠ n in atTop, Fintype.card Θ * 2 ≤ Fintype.card (D n) := by
  have l : LimitExperiment (records (powerPlan α) t) (result t) :=
    followup_limit start (power_bounded h.1) (power_fair h.2) (encodes t)
  have p (i : Θ) : 0 < ProbDist.uniform (R := ℝ) i := by rw [ProbDist.uniform_apply]; positivity
  rw [count_iff l p, posteriors a q p]

/-- A single statement for the very same observer and three rewards
on both sides. The output size need not be monotone. -/
theorem storage_threshold (h : 0 < α) :
    (∃ G : ∀ n, Channel (Row n) (D n) ℝ, RetainsValues (records (powerPlan α) nominate) G) ↔
      if α ≤ 1 / 2 then ∀ᶠ n in atTop, 6 ≤ Fintype.card (D n)
      else Tendsto (fun n => Fintype.card (D n)) atTop atTop := by
  split
  next l => simpa using strong_values (D := D) ⟨h.le, l⟩ nominates_all misses
  next l => exact weak_values (lt_of_not_ge l) nominate

end Rati.SLT.DiscountProbe.Exclusion
