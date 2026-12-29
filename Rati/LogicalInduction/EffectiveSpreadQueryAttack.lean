/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadQueryGrid
import Rati.LogicalInduction.EffectiveSpreadFeed

/-!
# A single joint reader defeating every unit market

At each stage the two tapes select a spread order. The sale count
can be reconstructed from earlier prices alone.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Query

open Adaptive

variable {ι κ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {f : ι → ℚ → Bool} {g : κ → ℚ → Bool} {A : Set (ι → Bool)} {B : Set (κ → Bool)}
  {claim : ℕ → Φ}

/-- The policy is chosen before the market. Local termination holds on
every promised pair of tapes, including those no unit prices produce. -/
theorem attack (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (subA : Dialogue.truthful f ⊆ A) (subB : Dialogue.truthful g ⊆ B)
    (coverA : Dialogue.CountableSubcover A) (coverB : Dialogue.CountableSubcover B)
    (noA : ¬ Room f A) (noB : ¬ Room g B) :
    ∃ r : (ι → Bool) × (κ → Bool) → Policy (Option Φ), Finishes A B r ∧
      ∀ P : Market (Option Φ) ℚ, Reader.UnitPrices P →
        ExploitsStream (worlds W) (pay eval) P
          (joint (Reader.answers f) (Reader.answers g) claim r P) := by
  let d (n k : ℕ) :=
    Classical.choice (decision claim subA subB coverA coverB noA noB n k)
  let orders : Orders ((ι → Bool) × (κ → Bool)) Φ :=
    ⟨fun n k => (d n k).size, fun n k => (d n k).rank⟩
  obtain ⟨hit, _, success⟩ := Feed.rounds cap unit zero orders
    (h := fun _ p q => (Reader.answers f p, Reader.answers g q))
    (fun P prices n k _ => (d n k).exact P prices)
  refine ⟨orders.policy claim hit, ?_, success⟩
  intro n h a ha b hb
  obtain ⟨k, day⟩ := orders.policy_day claim hit n h
  obtain ⟨S, T, local_eq⟩ := (d n k).local_choice a ha b hb
  refine ⟨S, T, fun x hx y hy left right => ?_⟩
  rw [day, day]
  simp only [orders, local_eq _ hx _ hy left right]

end Rati.LogicalInduction.Universal.Effective.Spread.Query
