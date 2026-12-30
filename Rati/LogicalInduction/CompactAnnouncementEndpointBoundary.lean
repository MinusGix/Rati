/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementEndpointTrade

/-!
# The exact cash threshold for eventual and bounded-time wins

The critical stake is a win at every starting date. No single
finite horizon works at this stake. Any larger stake has a finite
certificate. Any smaller stake admits an indefinite defense.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Endpoint

variable {w q h u : ℚ} {r : Unit → ℚ} {b₀ : Gamble Unit ℚ}

theorem finish (marks : ∀ w, value b₀ (pay w) = ε + w / 2)
    (pos : 0 < ε) (enough : 1 / 2 ≤ ε + 3 / 2 * lower n) :
    Wins worlds pay menus n b₀ := by
  have lt : lower n < 1 / 2 := (below n).trans (by norm_num)
  apply Wins.play
  refine ⟨_, bid (lower n) 1, ?_, fun p fit => .inl ⟨1, top _, ?_⟩⟩
  · intro p w hw
    apply LE.le.trans _ (risk b₀ p lt zero_le_one hw.1)
    rw [marks]
    linarith only [enough, hw.1]
  rw [gain b₀ 1 lt fit, marks]
  linarith only [pos, fit.2]

theorem critical (n : ℕ) : Wins worlds pay menus n (1 / 4, 0) := by
  let a : Gamble Unit ℚ := (1 / 4, 0)
  have lt : (0:ℚ) < 1 / 2 := by norm_num
  have ok (p) : Solvent worlds pay n (next a p (buy 0 (1 / 2) p)) := by
    intro w hw
    apply LE.le.trans _ (risk a p lt (by norm_num) ((nonneg n).trans hw.1))
    simp only [a, value_cash]
    norm_num
  apply Wins.play
  refine ⟨_, bid 0 (1 / 2), ok, fun p fit => .inr ?_⟩
  let ε := 1 / 4 - p () / 2
  have pos : 0 < ε := by unfold ε; linarith only [fit.2]
  obtain ⟨m, le, enough⟩ := late (n+1) pos
  refine Wins.wait (m := m) (finish ?_ pos enough) ((ok p).later (Nat.le_succ _)) le
  intro w
  rw [gain a w lt fit]
  simp only [a, value_cash, ε]
  ring

theorem wins_iff (n) : Wins worlds pay menus n (c, 0) ↔ 1 / 4 ≤ c := by
  refine ⟨fun win => le_of_not_gt fun lt => safe lt _ win, fun le => ?_⟩
  exact (critical n).more (by intro _ _; simpa using le)

theorem within_iff (n) : (∃ k, Within worlds pay menus k n (c, 0)) ↔ 1 / 4 < c := by
  constructor
  · rintro ⟨k, hit⟩
    by_contra! le
    exact no_deadline n k (hit.more (by intro _ _; simpa using le))
  intro lt
  obtain ⟨k, hit⟩ := finite_cash cap (critical n) lt
  exact ⟨k, hit.within⟩

theorem certificate_iff (n) : (∃ k, Certificate worlds pay menus k n (c, 0)) ↔ 1 / 4 < c :=
  ⟨fun ⟨k, hit⟩ => (within_iff n).mp ⟨k, hit.within⟩, finite_cash cap (critical n)⟩

end Endpoint

end Announcement

end Rati.LogicalInduction.Compact
