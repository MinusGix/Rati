/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadPair
import Rati.LogicalInduction.EffectiveDialogueCover

/-!
# Asking questions about the two prices

A joint reader must be able to decide today's orders using finite
parts of both answer tapes. The tapes may be subject to separate
promises. The local condition looks for an interval and a permitted
tape whose every finite restriction occurs densely on that interval.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread.Query

open Adaptive

variable {ι κ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {f : ι → ℚ → Bool} {g : κ → ℚ → Bool} {A : Set (ι → Bool)} {B : Set (κ → Bool)}
  {claim : ℕ → Φ} {v : World}

def Room (f : ι → ℚ → Bool) (A : Set (ι → Bool)) : Prop :=
  ∃ l u : ℚ, 0 ≤ l ∧ l < u ∧ u ≤ 1 ∧ ∃ a ∈ A, Reader.Center f l u a

def Finishes (A : Set (ι → Bool)) (B : Set (κ → Bool))
    (r : (ι → Bool) × (κ → Bool) → Policy (Option Φ)) : Prop :=
  ∀ (n : ℕ) (h : Fin n → Option Φ → ℚ), ∀ a ∈ A, ∀ b ∈ B, ∃ S : Finset ι, ∃ T : Finset κ,
    ∀ x ∈ A, ∀ y ∈ B, Reader.Match S x a → Reader.Match T y b →
      (r (x,y)).day n h = (r (a,b)).day n h

def Protects (W : WorldStream World) (eval : World → Φ → ℚ)
    (f : ι → ℚ → Bool) (g : κ → ℚ → Bool) (claim : ℕ → Φ)
    (A : Set (ι → Bool)) (B : Set (κ → Bool)) : Prop :=
  ∀ C : Set ((ι → Bool) × (κ → Bool) → Policy (Option Φ)), C.Countable →
    (∀ r ∈ C, Finishes A B r) → ∃ P : Market (Option Φ) ℚ, Reader.UnitPrices P ∧
      IsLogicalInductorStream (worlds W) (pay eval)
        ((fun r => joint (Reader.answers f) (Reader.answers g) claim r P) '' C) P

end Rati.LogicalInduction.Universal.Effective.Spread.Query
