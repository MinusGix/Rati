/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelUnbounded

/-!
# When are amplified tests redundant in evidence form?

Either bounded payoffs or bounded permitted quotes, separately
for each coordinate, make the extra tests free. In particular,
the old and amplified criteria coincide on grids.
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


theorem of_grid (grid : Grid A) : LocallyBounded s eval A := by
  intro j
  obtain ⟨K, top⟩ := ((grid.prices j).image abs).bddAbove
  exact .inr ⟨K, fun p hp => top ⟨_, ⟨p, hp, rfl⟩, rfl⟩⟩

theorem future_equiv (live : ∀ n, (W.atDay n).Nonempty) (all : UniformlyResolves W eval)
    (box : ∀ᶠ n in atTop, LocallyBounded (W.atDay n) eval (D n)) :
    FutureBudget W eval D ↔ Panel.FutureBudget W eval D := by
  obtain ⟨f, rule⟩ := all.horizon (e := fun i => (1 / 2 : ℚ) ^ (i+1)) (fun _ => by positivity)
  obtain ⟨_, sample⟩ := samples_exist live eval f
  rw [future_iff rule half_cost sample live, Panel.future_iff rule half_cost sample live,
    budget_iff box]

theorem evidence_attack (contracts : Contracts W eval) (gaps : ∀ᶠ n in atTop, Gaps (D n))
    (bad : ¬ Priceable W eval D) :
    ∃ z, Risk.Backed W eval z ∧ Forces W eval D z := by
  by_cases plain : Panel.Priceable W eval D
  case neg => exact Panel.evidence_attack contracts gaps plain
  have fail : ¬ ((∀ n, (W.atDay n).Nonempty) → FutureBudget W eval D) :=
    fun h => bad ⟨plain.1, plain.2.1, fun live => ⟨(plain.2.2 live).1, h live⟩⟩
  push Not at fail
  obtain ⟨live, miss⟩ := fail
  obtain ⟨z, low, high⟩ := future_attack live contracts miss
  exact ⟨z, low, high.forces live⟩

theorem evidence_criterion [Nonempty (C → V)] (contracts : Contracts W eval)
    (gaps : ∀ᶠ n in atTop, Gaps (D n)) :
    (Individual W eval D ↔ Priceable W eval D) ∧
    (Joint W eval D ↔ Priceable W eval D) ∧
    (Selects C V W eval D ↔ Priceable W eval D) ∧
    ((∃ z, Risk.Backed W eval z ∧ Forces W eval D z) ↔ ¬ Priceable W eval D) := by
  have sel : Priceable W eval D → Selects C V W eval D := Priceable.select contracts.uniform
  have need (ok : Individual W eval D) : Priceable W eval D := by
    by_contra bad
    obtain ⟨_, low, high⟩ := evidence_attack contracts gaps bad
    exact ok.reject low high
  exact ⟨⟨need, fun ok => (sel ok).joint.individual⟩,
    ⟨fun h => need h.individual, fun ok => (sel ok).joint⟩, ⟨fun h => need h.joint.individual, sel⟩,
    ⟨fun ⟨_, low, high⟩ ok => (sel ok).joint.individual.reject low high,
      evidence_attack contracts gaps⟩⟩

theorem priceable_iff (all : UniformlyResolves W eval)
    (box : ∀ᶠ n in atTop, LocallyBounded (W.atDay n) eval (D n)) :
    Priceable W eval D ↔ Panel.Priceable W eval D := by
  unfold Priceable Panel.Priceable
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun live =>
    and_congr_right fun _ => future_equiv live all box

theorem local_criterion [Nonempty (C → V)] (contracts : Contracts W eval)
    (box : ∀ᶠ n in atTop, LocallyBounded (W.atDay n) eval (D n))
    (gaps : ∀ᶠ n in atTop, Gaps (D n)) :
    (Individual W eval D ↔ Panel.Priceable W eval D) ∧
    (Joint W eval D ↔ Panel.Priceable W eval D) ∧
    (Selects C V W eval D ↔ Panel.Priceable W eval D) ∧
    ((∃ z, Risk.Backed W eval z ∧ Forces W eval D z) ↔ ¬ Panel.Priceable W eval D) := by
  rw [← priceable_iff contracts.uniform box]
  exact evidence_criterion contracts gaps

end Scaled
end Panel

end Rati.LogicalInduction.Compact
