/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityThresholdTest
import Rati.Condensation.ParityMonitorTail
import Rati.Learning.RemainingBudget

/-!
# One executable procedure for stopping and for three-way prediction

Check at each doubling time, refining the crossing to width at most
the reciprocal sample size. If observation continues, the displayed
answer stabilizes even at equality. Silence is then a revisable guess
of a tie. It cannot certify equality at a finite time.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set Filter Topology Masks Priority Rati.Learning

open MeasureTheory Classification ProbDist

variable {X : Type}

/-- The three asymptotic outcomes. Below and above the crossing,
return the truth value of strict improvement. -/
def outcome (P : Population X) : Option Bool :=
  if P.n.p = star.p then none else some (maskAnswer P)

theorem clears_threshold (p : ℝ) : Clears threshold p ↔ p ≠ star.p := by
  constructor
  · rintro ⟨ε,he,h⟩ rfl
    obtain ⟨j,hj⟩ := h.exists
    have k := (threshold j).valid
    rcases hj with a | a <;> linarith only [a,k.1,k.2,he.1]
  exact fun hp => clears_of_limit threshold_limits.1 threshold_limits.2 (lt_or_gt_of_ne hp)

theorem outcome_default (P : Population X) : (outcome P).getD false = maskAnswer P := by
  rw [outcome]
  split
  · rename_i he
    simp [maskAnswer,Classification.above,Population.noise,he]
  rfl

variable [Fintype X] [DecidableEq X]

/-- At check `j`, `2^j` samples are available. The first 59 checks
use the fixed certificate. For larger samples the precision grows. -/
def watch (k : ℕ) : Decision (X × X) Bool := monitor threshold k

variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem watch_safe (k : ℕ) : Safe (reportChannel X) maskAnswer (watch k) (1 / 2^k) :=
  monitor_safe threshold k

/-- The bound also applies to any choice of when to stop inspecting
the stream, including the first answer. -/
theorem watch_first (k : ℕ) (P : Population X) :
    (reportChannel X P).stream.real
      {x | ∃ a, (watch k).firstAnswer x = some a ∧ a ≠ maskAnswer P} ≤ 1 / 2^k :=
  (watch_safe k).firstAnswer P

theorem watch_later (k J : ℕ) :
    Safe (reportChannel X) maskAnswer ((watch k).delay (2^J)) (Dyadic.remaining (1 / 2^k) J) := by
  apply Dyadic.safe_after (F := inspect threshold k) (by positivity)
  intro P j
  exact ((threshold j).test_error _ P _).trans (Dyadic.exponent_budget k j)

theorem watch_correct (k : ℕ) (P : Population X) (hp : P.n.p ≠ star.p) :
    ((watch k).correct (some (maskAnswer P))).Exponential (reportChannel X P) :=
  monitor_correct P ((clears_threshold _).mpr hp) k

/-- The probability of any definite answer at or after `2^J` samples
at the crossing. -/
theorem watch_tie (k J : ℕ) (P : Population X) (hp : P.n.p = star.p) :
    (reportChannel X P).stream.real (((watch k).correct none).laterFailure (2^J)) ≤
      2 * ((1 / 2^k) / ((J:ℝ)+1)) :=
  (watch_later k J).no_answer_tail fun h => (mask_local P).mp h hp

/-- The display becomes correct forever with probability one,
including eventual silence at the exact tie. -/
theorem watch_stabilizes (k : ℕ) : Stabilizes (reportChannel X) outcome (watch k) := by
  intro P
  rw [outcome]
  split
  · rename_i hp
    exact Decision.eventually_none (Dyadic.remaining_limit (1 / 2^k))
      (fun J => ⟨2^J,watch_later k J⟩) fun hl => (mask_local P).mp hl hp
  exact (watch_correct k P ‹_›).eventually

theorem watch_stopping (k : ℕ) :
    IsStoppingTime (sampleFiltration (X × X)) (watch k).answers.first := PrefixEvent.stopping _

/-- An exponential tail for waiting and a bound on the probability
of failing to give the correct final answer. -/
theorem watch_stops (k : ℕ) (P : Population X) (hp : P.n.p ≠ star.p) :
    (∀ᵐ x ∂(reportChannel X P).stream, (watch k).answers.first x < ⊤) ∧
    (∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop, (reportChannel X P).stream.real
      {x | (n : WithTop ℕ) < (watch k).answers.first x} ≤ b^n) ∧
    (reportChannel X P).stream.real {x | (watch k).firstAnswer x ≠ some (maskAnswer P)} ≤
      1 / 2^k := by
  have h := monitor_answers P ((clears_threshold _).mpr hp) k
  exact ⟨(PrefixEvent.first_ae_iff _ _).mpr h.ever,h.first_tail,(watch_safe k).error P h.ever⟩

/-- The displayed three-way prediction has an exponential last-error
tail exactly at the laws where stopping is possible. -/
theorem watch_last_error (k : ℕ) (P : Population X) :
    (∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (reportChannel X P).stream.real (((watch k).correct (outcome P)).laterFailure n) ≤ b^n)
      ↔ P.n.p ≠ star.p := by
  constructor
  · intro h
    have he := ((watch k).last_error (reportChannel X) outcome P).mp h
    obtain ⟨d,hd,t⟩ := (watch_stabilizes k).consistent.separated he
    apply (mask_separated P).mp
    refine ⟨d,hd,fun u hu hv => ?_⟩
    rw [← outcome_default P,← outcome_default u,t u hu hv]
  intro h
  rw [outcome,ite_eq_right h]
  exact (PrefixEvent.exponential_iff_later _ _).mp (watch_correct k P h)

/-- A total revisable prediction of strict gain. This default for
silence is not used for the stopping guarantee. -/
def predict (k : ℕ) : Reports (X × X) Bool := fun n w => (watch k n w).getD false

theorem predict_stabilizes (k : ℕ) : Stabilizes (reportChannel X) maskAnswer (predict k) := by
  intro P
  filter_upwards [watch_stabilizes k P] with x hx
  filter_upwards [hx] with n hn
  exact (congrArg (fun v : Option Bool => v.getD false) hn).trans (outcome_default P)

end Rati.Condensation.NoisyParity.Refined.Fit
