/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactLanguageEndpoint
import Rati.LogicalInduction.CompactRiskRecurring

/-!
# Arbitrary streams of true and false decisions

At a true claim measure the discount from one. At a false claim
measure it after complementing the quote, so the discount is the
original price. The losses in a portfolio are the stakes on the
claims that a live world gets wrong relative to the eventual answers.
These answers need not be jointly realized by any world.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Decision

open Risk (Classifies Priceable Full Model Viable RepeatedTest)
open Language.Endpoint (adjust)

variable {Φ World C V : Type*} {W : WorldStream World}
  {truth : World → Φ → Bool} {answer : Φ → Bool} {D : ℕ → Φ → Set ℚ}
  {A : Set ℚ} {b : Bool} {n : ℕ} {j : Φ}

def bit (b : Bool) : ℚ := if b then 1 else 0

def pay (truth : World → Φ → Bool) (w : World) (j : Φ) := bit (truth w j)

def agree (truth : World → Φ → Bool) (answer : Φ → Bool) (w : World) (j : Φ) : ℚ :=
  if truth w j = answer j then 1 else 0

def orient (b : Bool) (p : ℚ) := if b then p else 1 - p

def aligned (D : ℕ → Φ → Set ℚ) (answer : Φ → Bool) (n : ℕ) (j : Φ) :=
  orient (answer j) '' D n j

def Decides (W : WorldStream World) (truth : World → Φ → Bool) (answer : Φ → Bool) :=
  ∀ j, ∃ n, ∀ w ∈ W.atDay n, truth w j = answer j

theorem model (done : Decides W truth answer) (live : ∀ n, (W.atDay n).Nonempty) :
    Model W (agree truth answer) where
  unit w _ j := by unfold agree; split <;> norm_num
  live := live
  fades := Risk.fades_of_final fun j => by
    obtain ⟨m, all⟩ := done j
    exact ⟨m, fun w hw => by simp [agree, all w hw]⟩

theorem full : Full W (agree truth answer) := by
  intro i active
  unfold Risk.Open Risk.Known at active
  push Not at active
  obtain ⟨w, live, different⟩ := active
  exact ⟨w, live, by unfold agree at different ⊢; split at different <;> simp_all⟩

theorem known_iff :
    Risk.Known W (agree truth answer) (n, j) ↔ ∀ w ∈ W.atDay n, truth w j = answer j := by
  simp [Risk.Known, agree]

theorem open_iff :
    Risk.Open W (agree truth answer) (n, j) ↔ ∃ w ∈ W.atDay n, truth w j ≠ answer j := by
  rw [Risk.Open, known_iff]
  push Not
  rfl

def scale (answer : Φ → Bool) (j : Φ) : ℚ := if answer j then 1 else -1

theorem adjust_eq (answer : Φ → Bool) (j : Φ) :
    adjust (bit ∘ answer) (scale answer) j = orient (answer j) := by
  funext p
  cases eq : answer j <;> simp [adjust, bit, scale, eq, orient]

theorem score_eq :
    Language.Endpoint.score (pay truth) (bit ∘ answer) (scale answer) = agree truth answer := by
  funext w j
  rw [Language.Endpoint.score, adjust_eq]
  unfold pay
  cases left : truth w j <;> cases right : answer j <;> norm_num [orient, bit, agree, left, right]

theorem menu_eq : Language.Endpoint.menu D (bit ∘ answer) (scale answer) = aligned D answer := by
  funext n j
  rw [Language.Endpoint.menu, adjust_eq]
  rfl

theorem transport [Nonempty (C → V)] {test : Prop}
    (result : Classifies C V W (agree truth answer) (aligned D answer) test) :
    Classifies C V W (pay truth) D test := by
  rw [← score_eq, ← menu_eq] at result
  exact Language.Endpoint.transport (fun j => by unfold scale; split <;> norm_num) result

/-- Only per-claim eventual decision is assumed. -/
theorem priceable [Nonempty (C → V)] (done : Decides W truth answer) :
    Classifies C V W (pay truth) D (Priceable W (agree truth answer) (aligned D answer)) := by
  apply transport
  apply Risk.complete
  · intro w _ j
    unfold agree
    split <;> norm_num
  intro j
  obtain ⟨m, all⟩ := done j
  exact ⟨m, fun w hw => by simp [agree, all w hw]⟩

theorem criterion [Nonempty (C → V)] (done : Decides W truth answer)
    (live : ∀ n, (W.atDay n).Nonempty) :
    Classifies C V W (pay truth) D (Viable W (agree truth answer) (aligned D answer)) := by
  rw [← propext (Risk.priceable_iff_viable (model done live) full)]
  exact priceable done

theorem repeated [Nonempty (C → V)] (done : Decides W truth answer)
    (live : ∀ n, (W.atDay n).Nonempty)
    {U : Finset (Set ℚ)} (finite : ∀ n j, aligned D answer n j ∈ U) :
    Classifies C V W (pay truth) D (RepeatedTest W (agree truth answer) (aligned D answer)) := by
  have iff := (Risk.priceable_iff_viable (D := aligned D answer) (model done live) full).trans
    (Iff.intro (Risk.Viable.repeated (model done live)) (fun ok => ok.viable finite))
  rw [← propext iff]
  exact priceable done

end Decision

end Rati.LogicalInduction.Compact
