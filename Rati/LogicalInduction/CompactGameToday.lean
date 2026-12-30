/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameHull
import Rati.LogicalInduction.CompactGameDescribe

/-!
# Replacing an imaginary quote with an allowed one

Only finitely many traders are active on a given date. Match both
the entries that determine their orders and the entries those
orders trade. The traders can read the entire past without restriction.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

open Replay

def Today (z : Strategy Φ) := ∀ n H, Reads (request z n H)

theorem Local.today (h : Local z) : Today z := by
  intro n H
  apply (h n).comp (u := fun p => Function.uncurry (Function.update H n p))
  rintro ⟨t, j⟩
  by_cases eq : t = n
  · subst t
    simpa only [Function.uncurry_apply_pair, Function.update_self] using
      (Reads.get (V := ℚ) j)
  simp only [Function.uncurry_apply_pair, Function.update_of_ne eq]
  exact Reads.const _

theorem today_replay (read : ∀ k, Today (f k)) : CanReplay D (complete D) f := by
  classical
  intro n p inside H
  let L := board f n H
  obtain ⟨F, ok⟩ := Reads.finite (u := L) (fun k => read k.val n H) univ p
  let S := univ.biUnion fun k => (L k p).support
  obtain ⟨r, fit, eq⟩ := inside (F ∪ S)
  refine ⟨r, fit, fun k => ?_⟩
  have same : L k p = L k r := ok r (fun _ hj => eq _ (mem_union_left _ hj)) k (mem_univ _)
  have pay : Universal.value p (L k p) = Universal.value r (L k p) :=
    Universal.value_congr fun j hj => eq j
      (mem_union_right _ (mem_biUnion.mpr ⟨k, mem_univ _, hj⟩))
  change |Universal.value p (L k r) - Universal.value r (L k r)| ≤ _
  rw [← same, pay, sub_self, abs_zero]
  positivity

def Observers (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  ∀ f : Family Φ, (∀ k, IsCausal (f k)) → (∀ k, Today (f k)) →
    ∃ P, Panel.Fits D P ∧ Protects W eval f P

def Informed (C V : Type*) (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) :=
  ∀ e : (C → V) → Family Φ, (∀ u k, IsCausal (e u k)) → (∀ u k, Today (e u k)) →
    Described e →
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Panel.Fits D (P u)) ∧ ∀ u, Protects W eval (e u) (P u)

theorem observers (ok : Viable W eval (complete D)) : Observers W eval D :=
  fun _ act read => Replay.protect ok act (today_replay read)

theorem informed (ok : Viable W eval (complete D)) : Informed C V W eval D :=
  fun _ act read desc => Replay.select ok act desc fun u => today_replay (read u)

theorem Observers.answers (ok : Observers W eval D) : Answers .exact W eval D := by
  intro z legal _
  obtain ⟨P, fit, safe⟩ := ok (fun _ => z) (fun _ => legal.causal)
    (fun _ => (legal.reads trivial).today)
  exact ⟨P, fit, protects_iff.mp safe 0⟩

theorem Informed.observers [Nonempty (C → V)] (ok : Informed C V W eval D) :
    Observers W eval D := by
  intro f act read
  obtain ⟨u⟩ := ‹Nonempty (C → V)›
  obtain ⟨P, _, fit, safe⟩ := ok (fun _ => f) (fun _ => act) (fun _ => read)
    (fun _ _ _ => Reads.const _)
  exact ⟨P u, fit u, safe u⟩

end Game

end Rati.LogicalInduction.Compact
