/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementLawClearing

/-!
# Pricing known laws to every polynomial order

Replace the quantifier over multiplier syntax by a finite panel
of observed coordinates and one natural number. Both can vary
with the finite list of laws under consideration.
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

namespace Laws

open Game.Replay (Request)
open UnitStake (Floor limited has_floor)
open Mixtures (gain ClearsRisk AlmostOne)

variable {A : Set (Φ → ℚ)} {F : Finset Φ} {T : Finset (Portfolio Φ ℚ)}
  {q : Portfolio Φ ℚ} {L : Request Φ} {x : (Φ → ℚ) → ℚ}

variable {G : Finset Φ} {k j : ℕ} {y : (Φ → ℚ) → ℚ}

def height (F : Finset Φ) (p : Φ → ℚ) := 2 + ∑ i ∈ F, |p i|

theorem two (F : Finset Φ) (p : Φ → ℚ) : 2 ≤ height F p :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

theorem one (F : Finset Φ) (p : Φ → ℚ) : 1 ≤ height F p := one_le_two.trans (two F p)

theorem power (F : Finset Φ) (k : ℕ) : Scalar Φ (fun p => height F p ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using Scalar.const (Φ := Φ) 1
  | succ k ih =>
    have ok : Scalar Φ (height F) := (Scalar.const 2).add
      (Scalar.sum (u := fun i p => |p i|) F fun i _ => (Scalar.price i).abs)
    simp only [pow_succ]
    exact ih.mul ok

theorem grow (inc : F ⊆ G) (le : j ≤ k) (p) : height F p ^ j ≤ height G p ^ k := by
  have step : height F p ≤ height G p :=
    add_le_add_right (sum_le_sum_of_subset_of_nonneg inc fun _ _ _ => abs_nonneg _) _
  exact (pow_le_pow_left₀ (zero_le_one.trans (one ..)) step _).trans
    (pow_le_pow_right₀ (one ..) le)

def Controlled (x : (Φ → ℚ) → ℚ) := ∃ F k, ∀ p, |x p| ≤ height F p ^ k

theorem together (a : Controlled x) (b : Controlled y) :
    ∃ F k, ∀ p, |x p| ≤ height F p ^ k ∧ |y p| ≤ height F p ^ k := by
  classical
  obtain ⟨F, j, l⟩ := a
  obtain ⟨G, k, r⟩ := b
  exact ⟨F ∪ G, max j k, fun p =>
    ⟨(l p).trans (grow subset_union_left (le_max_left ..) p),
      (r p).trans (grow subset_union_right (le_max_right ..) p)⟩⟩

theorem controlled (run : Scalar Φ x) : Controlled x := by
  classical
  induction run with
  | const c =>
    obtain ⟨i, big⟩ := exists_nat_gt |c|
    have le : (i:ℚ) ≤ 2 ^ i := by exact_mod_cast (Nat.lt_two_pow_self (n := i)).le
    exact ⟨∅, i, fun p => (big.le.trans le).trans (pow_le_pow_left₀ (by norm_num) (two _ p) i)⟩
  | price i =>
    exact ⟨{i}, 1, fun p => by simp [height]⟩
  | add _ _ a b =>
    obtain ⟨F, k, cap⟩ := together a b
    refine ⟨F, k+1, fun p => ?_⟩
    rw [pow_succ]
    exact (abs_add_le ..).trans ((add_le_add (cap p).1 (cap p).2).trans
      (by
        rw [← mul_two]
        exact mul_le_mul_of_nonneg_left (two ..) (pow_nonneg (zero_le_one.trans (one ..)) _)))
  | mul _ _ a b =>
    obtain ⟨F, k, cap⟩ := together a b
    refine ⟨F, k+k, fun p => ?_⟩
    rw [abs_mul, pow_add]
    exact mul_le_mul (cap p).1 (cap p).2 (abs_nonneg _) ((abs_nonneg _).trans (cap p).1)
  | @max x y _ _ a b =>
    obtain ⟨F, k, cap⟩ := together a b
    refine ⟨F, k, fun p => ?_⟩
    change |max (x p) (y p)| ≤ _
    rcases max_choice (x p) (y p) with eq | eq
    · rw [eq]; exact (cap p).1
    rw [eq]; exact (cap p).2
  | @safeInv x _ _ =>
    refine ⟨∅, 0, fun p => ?_⟩
    have pos : 0 < max 1 (x p) := zero_lt_one.trans_le (le_max_left ..)
    rw [pow_zero, abs_of_pos (one_div_pos.mpr pos)]
    exact (div_le_one pos).mpr (le_max_left ..)

def Rapid (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ T : Finset (Portfolio Φ ℚ), (∀ q ∈ T, Known s eval q) →
    ∀ (F : Finset Φ) (k : ℕ), ∃ p ∈ A, ∀ q ∈ T, ∀ w ∈ s,
      height F p ^ k * |Universal.value (eval w) q - Universal.value p q| ≤ 1

theorem prices_iff : Prices s eval A ↔ Rapid s eval A := by
  constructor
  · intro ok T laws F k
    obtain ⟨p, fit, pass⟩ := ok T laws _ (power F k) 1 one_pos
    refine ⟨p, fit, fun q hq w hw => ?_⟩
    have bound := pass q hq w hw
    rwa [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans (one ..)) _)] at bound
  intro ok T laws x run ε ep
  obtain ⟨F, k, bound⟩ := controlled ((Scalar.const ε⁻¹).mul run)
  obtain ⟨p, fit, pass⟩ := ok T laws F k
  refine ⟨p, fit, fun q hq w hw => ?_⟩
  have le := (mul_le_mul_of_nonneg_right (bound p) (abs_nonneg _)).trans (pass q hq w hw)
  rwa [← abs_mul, mul_assoc, abs_mul, abs_of_pos (inv_pos.mpr ep), inv_mul_le_iff₀ ep,
    mul_one] at le

end Laws

end Announcement

end Rati.LogicalInduction.Compact
