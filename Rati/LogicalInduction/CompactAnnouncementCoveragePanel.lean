/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCoverageDepth

/-!
# One price must support each possible winner

A trader fixes a live world and buys every underpriced nonnegative
book in a finite list. The weight of a book is its positive shortfall.
There is no choice between different winning worlds. Normalizing by
the combined payoff at that world protects the budget on every row.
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

namespace Coverage

open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)

variable {A B : Set (Φ → ℚ)} {z : Strategy Φ} {f : Family Φ}
  {L : Request Φ} {q : Portfolio Φ ℚ} {r : Φ → ℚ}

variable {T : Finset (Gamble Φ ℚ)} {w : World}

def Supports (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) (c : ℚ) :=
  ∀ w ∈ s, ∀ T : Finset (Gamble Φ ℚ), (∀ a ∈ T, ∀ v ∈ s, 0 ≤ value a (eval v)) →
    ∀ ε : ℚ, 0 < ε → ∃ p ∈ A, ∀ a ∈ T, c * value a (eval w) ≤ value a p + ε

def weight (c : ℚ) (r : Φ → ℚ) (a : Gamble Φ ℚ) (p : Φ → ℚ) :=
  max 0 (c * value a r - value a p)

noncomputable def basket (T : Finset (Gamble Φ ℚ)) (c : ℚ) (r p : Φ → ℚ) :=
  ∑ a ∈ T, weight c r a p • a

theorem weight_expr (c : ℚ) (r : Φ → ℚ) (a : Gamble Φ ℚ) : Scalar Φ (weight c r a) :=
  (Scalar.const 0).max ((Scalar.const _).sub ((Scalar.const a.1).add (.cost a.2)))

theorem basket_bid (T : Finset (Gamble Φ ℚ)) (c : ℚ) (r : Φ → ℚ) :
    Bid Φ (fun p => (basket T c r p).2) := by
  have eq p : (basket T c r p).2 = ∑ a ∈ T, weight c r a p • a.2 := by
    exact map_sum (LinearMap.snd ℚ ℚ (Portfolio Φ ℚ)) _ _
  simp only [eq]
  exact Bid.sum (u := fun a p => weight c r a p • a.2) T
    (fun a _ => (Bid.fixed a.2).scale (weight_expr ..))

theorem basket_pay (T : Finset (Gamble Φ ℚ)) (c : ℚ) (r v : Φ → ℚ) :
    Scalar Φ (fun p => value (basket T c r p) v) := by
  simp only [basket, value_sum, value_scale]
  exact Scalar.sum (u := fun a p => weight c r a p * value a v) T
    (fun _ _ => (weight_expr ..).mul (.const _))

theorem solvent_basket (low : ∀ a ∈ T, ∀ v ∈ s, 0 ≤ value a (eval v))
    (hw : w ∈ s) (c : ℚ) (r p : Φ → ℚ) : 0 ≤ value (basket T c r p) (eval w) := by
  simp only [basket, value_sum, value_scale]
  exact sum_nonneg fun a ha => mul_nonneg (le_max_left ..) (low _ ha w hw)

theorem gap_identity (T : Finset (Gamble Φ ℚ)) (c : ℚ) (r p : Φ → ℚ) :
    c * value (basket T c r p) r - value (basket T c r p) p =
      ∑ a ∈ T, weight c r a p ^ 2 := by
  simp only [basket, value_sum, value_scale, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold weight
  rcases le_total 0 (c * value a r - value a p) with le | le
  · rw [max_eq_right le]
    ring
  rw [max_eq_left le]
  ring

theorem normalized {x : (Φ → ℚ) → ℚ} (run : Scalar Φ x)
    (nn : ∀ p, 0 ≤ x p) (pos : 0 < ε) : Scalar Φ (fun p => 1 / (ε + x p)) := by
  have den := ((Scalar.const 1).add (run.mul (.const ε⁻¹))).safeInv.mul (.const ε⁻¹)
  convert den using 1
  ext p
  rw [max_eq_right (le_add_of_nonneg_right (mul_nonneg (nn p) (inv_pos.mpr pos).le))]
  rw [one_div, one_div, ← mul_inv, add_mul, one_mul, mul_assoc, inv_mul_cancel₀ pos.ne',
    mul_one]

theorem supports_of_safe (pos : 0 < c) (safe : ¬ Within W eval D 1 n (c, 0)) :
    Supports (W.atDay n) eval (D n) c := by
  intro w hw T low ε ep
  by_contra! fail
  let b := basket T c (eval w)
  let K p := ε^2 + value (b p) (eval w)
  let L p := (1 / K p) • (b p).2
  have kp p : 0 < K p := add_pos_of_pos_of_nonneg (sq_pos_of_pos ep)
    (solvent_basket low hw ..)
  have run : Bid Φ L := (basket_bid T c (eval w)).scale
    (normalized (basket_pay ..) (solvent_basket low hw c (eval w)) (sq_pos_of_pos ep))
  have mark p v : value (next (c, 0) p (L p)) (eval v) =
      c + (value (b p) (eval v) - value (b p) p) / K p := by
    have eq r : value (b p) r = (b p).1 + Universal.value r (b p).2 := rfl
    unfold L
    rw [mark_next, value_cash, Universal.value_smul, Universal.value_smul, ← mul_sub,
      one_div, inv_mul_eq_div, eq, eq, add_sub_add_left_eq_sub]
  have identity p : c * value (b p) (eval w) - value (b p) p =
      ∑ a ∈ T, weight c (eval w) a p ^ 2 := gap_identity ..
  apply safe
  rw [Within]
  refine ⟨L, run, fun p v hv => ?_, fun p fit => .inl ⟨w, hw, ?_⟩⟩
  · rw [mark, ← neg_le_iff_add_nonneg', le_div_iff₀ (kp p)]
    have nn : 0 ≤ c * value (b p) (eval w) - value (b p) p := by
      rw [identity]
      exact sum_nonneg fun _ _ => sq_nonneg _
    unfold K
    linarith only [nn, mul_nonneg pos.le (sq_nonneg ε), show 0 ≤ value (b p) (eval v) from
      solvent_basket low hv c (eval w) p]
  obtain ⟨a, ha, high⟩ := fail p fit
  have gt : ε < weight c (eval w) a p :=
    (show ε < c * value a (eval w) - value a p by linarith only [high]).trans_le
      (le_max_right ..)
  have big : ε^2 < c * value (b p) (eval w) - value (b p) p := by
    rw [identity]
    exact (pow_lt_pow_left₀ gt ep.le (show 2 ≠ 0 by decide)).trans_le
      (single_le_sum (fun j _ => sq_nonneg (weight c (eval w) j p)) ha)
  rw [mark, ← sub_lt_iff_lt_add', lt_div_iff₀ (kp p)]
  unfold K
  linarith only [big, mul_pos pos (sq_pos_of_pos ep)]

end Coverage

end Announcement

end Rati.LogicalInduction.Compact
