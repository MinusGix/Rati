/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityIntegerFit
import Rati.Condensation.ParityStopping
import Rati.Condensation.ParitySeparate
import Rati.Learning.SampleMap
import Rati.Learning.SequentialBudget

/-!
# Repeated rational tests on a stream of report pairs

At each doubling time use a certified enclosure of the transition and
spend that check's share of the error budget. The enclosure can be
constant or can improve over time.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority Filter Topology Classification

def Verdict.answer : Verdict → Option Bool
  | .noGain => some false
  | .helps => some true
  | .undecided => none

variable {X : Type} {N : ℕ}

theorem Verdict.wrong (P : Population X) (v : Verdict) :
    (∃ a, v.answer = some a ∧ a ≠ maskAnswer P) ↔ ¬ v.valid P.n := by
  cases v <;> cases h : maskAnswer P <;>
    simp [answer,Verdict.valid,← maskAnswer_iff P,h]

theorem Verdict.correct (P : Population X) {v : Verdict} (h : v.valid P.n)
    (ha : v ≠ .undecided) : v.answer = some (maskAnswer P) := by
  cases v <;> cases he : maskAnswer P <;>
    simp_all [answer,Verdict.valid,← maskAnswer_iff P]

variable [Fintype X]

/-- A finite report sample has the law obtained by forgetting each
latent world separately. -/
theorem Population.sample (P : Population X) (Q : (Fin N → X × X) → Prop) :
    ((reportChannel X P).iid N).chance Q =
      (P.μ.iid N).chance (fun w => Q (reports P.x ∘ w)) := by
  classical
  exact P.μ.p.iid_map_chance (reports P.x) N Q

variable [DecidableEq X]

/-- A fixed-sample verdict using the supplied enclosure. -/
def Window.test (W : Window) (k : ℕ) [NeZero N] (w : Fin N → X × X) : Option Bool :=
  (W.screen (Fintype.card X) N k (countFit w)).answer

theorem Window.test_eq (W : Window) (k : ℕ) [NeZero N] (w : Fin N → X × X) :
    W.test k w = (W.screen (Fintype.card X) N k (fitNoise w)).answer := by
  rw [Window.test,countFit_eq]

theorem fixed_test (k : ℕ) [NeZero N] (w : Fin N → X × X) :
    fixed.test k w = (assess k w).answer := fixed.test_eq k w

theorem Window.test_error (W : Window) (k : ℕ) (P : Population X) (N : ℕ) [NeZero N] :
    ((reportChannel X P).iid N).chance (fun w =>
      ∃ a, W.test k w = some a ∧ a ≠ maskAnswer P) ≤ 1 / 2^k := by
  rw [Population.sample]
  simp only [Window.test_eq, Verdict.wrong]
  apply W.screen_error P.valid k (fun w => fitNoise (reports P.x ∘ w))
  intro w
  obtain ⟨a,ha⟩ := (ones N).winner_exists (inputs (reports P.x ∘ w))
  exact ⟨_,sample_fit P.x w ha⟩

/-- The executable check at `2^j` draws. -/
def inspect (windows : ℕ → Window) (k j : ℕ) (w : Fin (2 ^ j) → X × X) : Option Bool :=
  (windows j).test (Dyadic.exponent k j) w

/-- At any sample size, display the result of the most recent complete
check. A consumer can stop at the first definite answer. -/
def monitor (windows : ℕ → Window) (k : ℕ) : Decision (X × X) Bool :=
  Dyadic.hold none (inspect windows k)

variable [MeasurableSpace X] [MeasurableSingletonClass X]

theorem monitor_safe (windows : ℕ → Window) (k : ℕ) :
    Safe (reportChannel X) maskAnswer (monitor windows k) (1 / 2^k) :=
  Dyadic.safe_hold fun P j => (windows j).test_error _ P _

theorem monitor_first (windows : ℕ → Window) (k : ℕ) (P : Population X) :
    (reportChannel X P).stream.real
      {x | ∃ a, (monitor windows k).firstAnswer x = some a ∧ a ≠ maskAnswer P} ≤ 1 / 2^k :=
  (monitor_safe windows k).firstAnswer P

end Rati.Condensation.NoisyParity.Refined.Fit
