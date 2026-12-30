/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactDecision

/-!
# One palette of prices for a language of decisions

At every eventual answer that actually occurs, prices must approach
that endpoint. For each answer with unresolved claims on arbitrarily
late dates, the palette must also be dense on an adjacent interval.
Infinite teams, unlimited delays and arbitrary truth dependencies
are allowed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Decision

open Risk (Classifies Priceable Full Model Viable RepeatedTest)
open Language.Endpoint (adjust)

variable {Φ World C V : Type*} {W : WorldStream World}
  {truth : World → Φ → Bool} {answer : Φ → Bool} {D : ℕ → Φ → Set ℚ}
  {A : Set ℚ} {b : Bool} {n : ℕ} {j : Φ}

def Frontier (W : WorldStream World) (truth : World → Φ → Bool) (answer : Φ → Bool) (b : Bool) :=
  ∀ n, ∃ j, answer j = b ∧ ∃ w ∈ W.atDay n, truth w j ≠ answer j

def Palette (W : WorldStream World) (truth : World → Φ → Bool) (answer : Φ → Bool) (A : Set ℚ) :=
  (∀ j, Band.close (orient (answer j) '' A)) ∧
    ∀ b, Frontier W truth answer b → Band.NearOne (orient b '' A)

theorem palette_iff (done : Decides W truth answer) :
    RepeatedTest W (agree truth answer) (aligned (fun _ _ => A) answer) ↔
      Palette W truth answer A := by
  constructor
  · rintro ⟨_, precise, openCells⟩
    constructor
    · intro j
      obtain ⟨k, fixed⟩ := done j
      exact precise _ fun m => ⟨max m k, le_max_left .., j, known_iff.mpr
        (fun w hw => fixed w (W.anti (le_max_right ..) hw)), rfl⟩
    intro b frontier
    apply openCells
    intro m
    obtain ⟨j, eq, active⟩ := frontier m
    exact ⟨m, le_rfl, j, open_iff.mpr active, by simp [aligned, eq]⟩
  rintro ⟨close, covers⟩
  refine ⟨fun _ j => ?_, fun U recurs => ?_, fun U recurs => ?_⟩
  · obtain ⟨p, fit, _⟩ := close j 1 one_pos
    exact ⟨p, fit⟩
  · obtain ⟨_, _, j, _, rfl⟩ := recurs 0
    exact close j
  by_contra fail
  have stop (b : Bool) : ∃ n, ∀ j, answer j = b → orient b '' A = U →
      ∀ w ∈ W.atDay n, truth w j = answer j := by
    by_cases same : orient b '' A = U
    · have ends : ¬ Frontier W truth answer b :=
        fun openNow => fail (same ▸ covers b openNow)
      unfold Frontier at ends
      push Not at ends
      obtain ⟨n, all⟩ := ends
      exact ⟨n, fun j eq _ => all j eq⟩
    exact ⟨0, fun _ _ eq => (same eq).elim⟩
  choose n all using stop
  obtain ⟨k, late, j, fresh, eq⟩ := recurs (max (n false) (n true))
  have le : n (answer j) ≤ k := by
    cases answer j
    · exact (max_le_iff.mp late).1
    exact (max_le_iff.mp late).2
  obtain ⟨w, hw, ne⟩ := open_iff.mp fresh
  exact ne (all (answer j) j rfl eq w (W.anti le hw))

theorem fixed [Nonempty (C → V)] (done : Decides W truth answer)
    (live : ∀ n, (W.atDay n).Nonempty) :
    Classifies C V W (pay truth) (fun _ _ => A) (Palette W truth answer A) := by
  classical
  let U := ({orient false '' A, orient true '' A} : Finset (Set ℚ))
  have finite (n j) : aligned (fun _ _ => A) answer n j ∈ U := by
    unfold aligned
    cases answer j <;> simp [U]
  rw [← propext (palette_iff done)]
  exact repeated done live finite

theorem close_of_near (rich : Band.NearOne A) : Band.close A := by
  obtain ⟨c, pos, _, room⟩ := rich
  intro ε ep
  have small := lt_min pos ep
  let r := min c ε / 2
  have rp : 0 < r := half_pos small
  obtain ⟨left, right⟩ := lt_min_iff.mp (half_lt_self small)
  obtain ⟨p, fit, above, below⟩ := room (r/2) r (half_pos rp) (half_lt_self rp) left
  exact ⟨p, fit, (abs_of_pos ((half_pos rp).trans above)).trans_le (below.trans right).le⟩

def Both (A : Set ℚ) := ∀ b, Band.NearOne (orient b '' A)

theorem both [Nonempty (C → V)] (done : Decides W truth answer)
    (live : ∀ n, (W.atDay n).Nonempty) (frequent : ∀ b, Frontier W truth answer b) :
    Classifies C V W (pay truth) (fun _ _ => A) (Both A) := by
  have eq : Palette W truth answer A ↔ Both A :=
    ⟨fun ok b => ok.2 b (frequent b), fun ok => ⟨fun j => close_of_near (ok (answer j)),
      fun b _ => ok b⟩⟩
  rw [← propext eq]
  exact fixed done live

end Decision

end Rati.LogicalInduction.Compact
