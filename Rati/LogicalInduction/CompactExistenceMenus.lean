/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceClock

/-!
# Which menus allow arbitrary analytic search?

The unit-funded single-trader threshold counts cells with infinitely
many choices. For countably many funded traders or for a single
trader with unrestricted losses it counts cells with two choices.
The cells need not be diagonal or arrive at successive dates.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Channel

def digit (n : ℕ) : ℚ := ((n + 1 : ℕ) : ℚ)⁻¹

def zeroOne (b : Bool) : ℚ := if b then 1 else 0

theorem digit_law (c : Channel D ℕ) (L : Bits → List ℕ → Prop) :
    region (bet (c.simulate digit (challenge L))) D = {u | Through (L u)} := by
  have key (u P) : Protects bits bitPayoff (bet (c.simulate digit (challenge L)) u) P ↔
      ∀ n, L u (node (c.data P) n) := by
    rw [bet_sim, challenge_correct]
    change (∀ n, L u (node (digits (propose (c.data P))) n)) ↔ _
    rw [digits_propose]
  ext u
  constructor
  · rintro ⟨P, _, ok⟩
    exact ⟨c.data P, (key u P).mp ok⟩
  rintro ⟨a, good⟩
  obtain ⟨P, legal, eq⟩ := c.data_onto a
  exact ⟨P, legal, (key u P).mpr (by rw [eq]; exact good)⟩

theorem bit_law (c : Channel D Bool) (L : Bits → List ℕ → Prop) :
    region (bet (c.simulate zeroOne (watch L))) D = {u | Through (L u)} := by
  ext u
  constructor
  · rintro ⟨P, _, ok⟩
    obtain ⟨a, _, good⟩ := watch_iff.mp ((c.bet_sim _ _ _ _).mp ok)
    exact ⟨a, good⟩
  rintro ⟨a, good⟩
  obtain ⟨P, legal, eq⟩ := c.data_onto (Branch.encode a)
  refine ⟨P, legal, (c.bet_sim _ _ _ _).mpr (watch_iff.mpr ⟨a, ?_, good⟩)⟩
  change Branch.Decodes (tape (quote (c.data P))) a
  rw [Profile.tape_quote, eq]
  exact Branch.decodes_encode a

theorem risk_law (c : Channel D Bool) (L : Bits → List ℕ → Prop) :
    region (risk (c.simulate zeroOne (successes (watch L)))) D = {u | Through (L u)} := by
  rw [← c.bit_law L]
  ext u
  refine exists_congr fun P => and_congr_right fun _ => ?_
  rw [risk_sim, bet_sim, risk_iff]
  exact progress_iff L u (c.view zeroOne P)

end Channel

theorem funded_few (live : Live D) (few : (Wide D).Finite) :
    Profile.FSigma S ↔
      ∃ T : Family Unit, Local T ∧ Timely T ∧ Funded T ∧ region T D = S := by
  constructor
  · exact quiet_realization live
  rintro ⟨T, read, _, low, rfl⟩
  exact covered read few fun u i P _ => ⟨1, low u i P⟩

theorem funded_wide (live : Live D) (big : (Wide D).Infinite) :
    Analytic S ↔
      ∃ T : Family Unit, Local T ∧ Timely T ∧ Funded T ∧ region T D = S := by
  constructor
  · intro h
    obtain ⟨L, level, law⟩ := h.tree
    obtain ⟨c⟩ := digits_channel live big
    exact ⟨_, (c.simulate_read _ (challenge_read level.read)).locality,
      (c.simulate_time _ (challenge_early _)).causal, bet_funded _,
      (c.digit_law L).trans (Set.ext law).symm⟩
  rintro ⟨T, read, _, _, rfl⟩
  exact upper_one read _

theorem countable_many (live : Live D) (many : (Many D).Infinite) :
    Analytic S ↔
      ∃ T : Family ℕ, Local T ∧ Timely T ∧ Funded T ∧ region T D = S := by
  constructor
  · intro h
    obtain ⟨L, level, law⟩ := h.tree
    obtain ⟨c⟩ := bits_channel live many
    exact ⟨_, (c.simulate_read _ (watch_read level.read)).locality,
      (c.simulate_time _ (watch_early _)).causal, bet_funded _,
      (c.bit_law L).trans (Set.ext law).symm⟩
  rintro ⟨T, read, _, _, rfl⟩
  exact upper read _

theorem risk_many (live : Live D) (many : (Many D).Infinite) :
    Analytic S ↔ ∃ T : Family Unit, Local T ∧ Timely T ∧ region T D = S := by
  constructor
  · intro h
    obtain ⟨L, level, law⟩ := h.tree
    obtain ⟨c⟩ := bits_channel live many
    exact ⟨_, (c.simulate_read _ (watch_read level.read).successes).risk,
      (c.simulate_time _ (watch_early _).successes).risk,
      (c.risk_law L).trans (Set.ext law).symm⟩
  rintro ⟨T, read, _, rfl⟩
  exact upper_one read _

end Existence

end Rati.LogicalInduction.Compact
