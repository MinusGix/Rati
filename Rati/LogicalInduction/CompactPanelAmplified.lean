/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelPenalty
import Rati.LogicalInduction.CompactPanelClearing
import Rati.LogicalInduction.CompactPanelEvidence

/-!
# The two-sided menu criterion with no payoff or price bounds

Amplifying just the constant positions permits unbounded prices
and arbitrary payoff functions. Positive instances admit selection
for countable adaptive families. Negative instances yield a single
funded strategy whose gain eventually clears every target at all
live worlds simultaneously.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

open Filter
open Universal

variable {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {H : (Φ → ℚ) → Portfolio Φ ℚ} {y z : (Φ → ℚ) → ℚ}

namespace Scaled


theorem attack (fund : DailyFunding W eval Q) (bad : ¬ Budget W eval Q D) :
    ∃ q, Risk.Backed W eval q ∧ Wins W eval D q := by
  by_cases filled : ∀ n, (D n).Nonempty
  case neg => exact Panel.attack fund (fun budget => filled budget.1)
  obtain ⟨m, B, pos, low⟩ := fund
  have unpaid : ¬ ∀ e : ℕ → ℚ, (∀ i, e i = 0 ∨ 0 < e i ∧ e i ≤ 1 ∧
      ¬ Test (W.atDay i) eval (Q i) (D i) (e i)) → FiniteCost e :=
    fun pay => bad ⟨filled, afford (checks := fun i => Test (W.atDay i) eval (Q i) (D i)) pay⟩
  push Not at unpaid
  obtain ⟨g, miss, large⟩ := unpaid
  have nonneg (i) : 0 ≤ g i := (miss i).elim (fun eq => eq.ge) (fun h => h.1.le)
  let e (i) := if m ≤ i then g i else 0
  have nn (i) : 0 ≤ e i := by
    unfold e
    split
    · exact nonneg i
    exact le_rfl
  have big : ¬ FiniteCost e := fun cost => large
    (cost.of_eventually_le nonneg ⟨m, fun i hi => (ite_eq_left hi).ge⟩)
  have per (i) : ∃ d : DayStrategy Φ ℚ, d.rank ≤ i ∧ ∀ P : Market Φ ℚ,
      (i < m → d.toPortfolio P = 0) ∧ Spread (W.atDay i) eval (d.toPortfolio P) 1 ∧
      0 ≤ edge (Q i) (P i) (d.toPortfolio P) ∧
      (P i ∈ D i → e i / 2 ≤ edge (Q i) (P i) (d.toPortfolio P)) := by
    rcases (lt_or_ge i m) with early | late
    · exact ⟨.zero, Nat.zero_le _, fun P => by
        simp [edge, e, early.not_ge, DayStrategy.toPortfolio_zero, Spread]⟩
    rw [show e i = g i from ite_eq_left late]
    rcases miss i with zero | ⟨positive, cap, fail⟩
    · exact ⟨.zero, Nat.zero_le _, fun P => by
        simp [edge, zero, DayStrategy.toPortfolio_zero, Spread]⟩
    obtain ⟨d, rank, ok⟩ := respond i positive cap fail
    exact ⟨d, rank, fun P => ⟨fun lt => (lt.not_ge late).elim, ok P⟩⟩
  choose d rank ok using per
  exact collect (q := ⟨d, rank⟩) pos low nn big fun P =>
    ⟨fun i => (ok i P).1, fun i => (ok i P).2.1, fun i => (ok i P).2.2.1,
      fun fit i => (ok i P).2.2.2 (fit i)⟩

theorem criterion [Nonempty (C → V)] (live : ∀ n, (W.atDay n).Nonempty)
    (contracts : Contracts W eval) (safe : IsLogicalInductorStream W eval Set.univ Q) :
    (Individual W eval D ↔ Budget W eval Q D) ∧
    (Joint W eval D ↔ Budget W eval Q D) ∧
    (Selects C V W eval D ↔ Budget W eval Q D) ∧
    ((∃ z, Risk.Backed W eval z ∧ Wins W eval D z) ↔ ¬ Budget W eval Q D) := by
  have sel : Budget W eval Q D → Selects C V W eval D := Budget.select safe
  have need (ok : Individual W eval D) : Budget W eval Q D := by
    by_contra fail
    obtain ⟨_, floor, win⟩ := attack (contracts.funding safe) fail
    exact ok.reject floor (win.forces live)
  exact ⟨⟨need, fun h => (sel h).joint.individual⟩,
    ⟨fun h => need h.individual, fun h => (sel h).joint⟩, ⟨fun h => need h.joint.individual, sel⟩,
    ⟨fun ⟨_, low, win⟩ h => (sel h).joint.individual.reject low (win.forces live),
      attack (contracts.funding safe)⟩⟩

end Scaled
end Panel

end Rati.LogicalInduction.Compact
