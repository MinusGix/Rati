/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSupportPrices

/-!
# Pricing definitions and pricing new names

The four observations are already available as portfolios of
positive-support claims and cash. Quoting at their derived prices
therefore preserves the adaptive theorem. Requiring the same menu
on every new name is a separate restriction.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Support

open FourValued FourValued.Observation
open Decision (Frontier Palette Decides orient Both)
open Risk (Classifies)

variable {α C V : Type*} {A : Set ℚ} {release : ℕ → Set (Formula α)} {n : ℕ}

open Language (Recipe)

def name (j : Claim α) : Formula α :=
  match j.2 with
  | positive => j.1
  | negative => .neg j.1
  | both => .conj j.1 (.neg j.1)
  | neither => .disj j.1 (.neg j.1)

def complement : Observation → Bool
  | neither => true
  | _ => false

def names : Recipe (Formula α) (Claim α) where
  cash _ j := if complement j.2 then 1 else 0
  legs _ j := [(name j, if complement j.2 then -1 else 1)]

theorem quote_names (p : Formula α → ℚ) (j : Claim α) :
    names.row n p j = if complement j.2 then 1 - p (name j) else p (name j) := by
  cases eq : complement j.2 <;> simp [names, Recipe.row, Language.amount, eq]
  ring

theorem realizes (release : ℕ → Set (Formula α)) :
    names.Realizes (stream release) (Decision.pay positiveOnly) (system release).eval := by
  rintro t w _ ⟨x, o⟩
  rw [quote_names]
  cases o
  · rfl
  · rfl
  · rfl
  change payoff (interpret w x) neither =
    1 - payoff (interpret w (.disj x (.neg x))) positive
  simp only [payoff, FourValued.gap]
  have flip (b : Bool) : (if !b then 1 else (0 : ℚ)) = 1 - (if b then 1 else 0) := by
    cases b <;> norm_num
  exact flip _

theorem definitions [Nonempty α] [Nonempty (C → V)] (done : EventuallyBoth release)
    (ok : PositiveTest release A)
    {e : (C → V) → ℕ → Adaptive.Policy (Claim α)} (visible : Uniform.Described e) :
    ∃ P : (C → V) → Market (Formula α) ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, P u n j ∈ A) ∧
      ∀ u, Protects (stream release) (system release).eval
        (fun k => (e u k).toTrader) (names.market (P u)) :=
  Recipe.publish (realizes release)
    ((positive_prices (C := C) (V := V) done).2.2.1.mpr ok) visible

def asymmetric := {p : ℚ | p = 0 ∨ 1/2 ≤ p ∧ p ≤ 1}

theorem endpoints (b : Bool) : Decision.bit b ∈ asymmetric := by
  cases b <;> norm_num [Decision.bit, asymmetric]

theorem upper : Band.NearOne asymmetric := by
  refine ⟨1/2, by norm_num, by norm_num, fun l r lo lt hi => ?_⟩
  obtain ⟨d, left, right⟩ := exists_between lt
  exact ⟨1 - d, .inr ⟨by linarith, by linarith⟩, by simpa, by simpa⟩

theorem lower : ¬ Band.NearOne (orient false '' asymmetric) := by
  rintro ⟨c, pos, _, room⟩
  have small := lt_min pos (by norm_num : (0 : ℚ) < 1/2)
  obtain ⟨r, rp, lt⟩ := exists_between small
  obtain ⟨_, ⟨p, fit, rfl⟩, low, high⟩ :=
    room (r/2) r (half_pos rp) (half_lt_self rp) (lt_min_iff.mp lt).1
  change r / 2 < 1 - (1 - p) at low
  change 1 - (1 - p) < r at high
  rcases fit with zero | large
  · linarith
  linarith only [high, large.1, (lt_min_iff.mp lt).2]

theorem positive_ok (release : ℕ → Set (Formula α)) : PositiveTest release asymmetric :=
  ⟨Decision.close_of_near upper, fun _ => upper⟩

/-- Every answer itself is allowed. Enforcing the same menu on all
four named observations nevertheless produces a funded obstruction. -/
theorem names_fail (done : EventuallyBoth release) (gap : Gap release) :
    ∃ q, Risk.Backed (stream release) (system release).eval q ∧
      Risk.Forces (stream release) (system release).eval (fun _ _ => asymmetric) q :=
  (all_open (C := ℕ) (V := Bool) done gap).2.2.2.mpr (fun both => lower (both false))

theorem names_iff [Nonempty α] (done : EventuallyBoth release) :
    Risk.Joint (stream release) (system release).eval (fun _ _ => asymmetric) ↔ ¬ Gap release := by
  rw [(all_prices (C := ℕ) (V := Bool) done).2.1]
  refine ⟨fun ok gap => lower (ok.2.2 gap),
    fun closed => ⟨positive_ok _, ?_, fun gap => (closed gap).elim⟩⟩
  exact fun ε ep => ⟨1, ⟨0, .inl rfl, by simp [orient]⟩, by simpa using ep.le⟩

end Support

end Rati.LogicalInduction.Compact
