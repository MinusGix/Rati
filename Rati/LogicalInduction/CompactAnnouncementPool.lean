/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementGuard

/-!
# Protecting a finite collection with one bid

Each account can cover its required marked position on the
rows where it remains active. A positive reserve pays for the
individual safeguards. If the carry for the whole collection
has a defense, one price protects every account together.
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

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

open Game (carry save carry_value)

def Safe (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (n : ℕ) (b : Gamble Φ ℚ) :=
  (∀ w ∈ W.atDay n, value b (eval w) ≤ 1) ∧ ¬ Wins W eval D (n+1) b

theorem Safe.smaller (h : Safe W eval D n b)
    (le : ∀ w ∈ W.atDay n, value a (eval w) ≤ value b (eval w)) :
    Safe W eval D n a := by
  exact ⟨fun w hw => (le w hw).trans (h.1 w hw),
    fun bad => h.2 (bad.more fun w hw => le w (W.anti (Nat.le_succ _) hw))⟩

variable {T : Finset I} {u : I → Gamble Φ ℚ} {v : I → (Φ → ℚ) → Gamble Φ ℚ}

theorem affordable
    (paid : ∀ w ∈ W.atDay n,
      c * ((∑ i ∈ T, value (u i) (eval w)) + save n + (T.card : ℚ) * ε) ≤ value a (eval w))
    (L : I → Request Φ) (p) (w) (hw : w ∈ W.atDay n) :
    c * ((∑ i ∈ T, (ε + value (next (u i) p (L i p)) (eval w))) + save n) ≤
      value (next a p (c • ∑ i ∈ T, L i p)) (eval w) := by
  simp only [mark_next, sum_add_distrib, sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Universal.value_smul, Universal.value_finset_sum]
  linarith only [paid w hw]

theorem protect_pool (live : (W.atDay n).Nonempty)
    (cap : FiniteUpside (W.atDay n) eval Set.univ) (cp : 0 < c)
    (safe : ¬ Wins W eval D n a) (start : ∀ i ∈ T, Solvent W eval n (u i))
    (cover : ∀ i ∈ T, Covers W eval n (u i) (v i))
    (room : ∃ d : ℚ, 0 < d ∧ ∀ w ∈ W.atDay n,
      c * ((∑ i ∈ T, value (u i) (eval w)) + save n + d) ≤ value a (eval w)) :
    ∃ p ∈ D n, Safe W eval D n (carry c n (∑ i ∈ T, v i p)) := by
  obtain ⟨d, dp, paid⟩ := room
  let ε := d / ((T.card : ℚ) + 1)
  have pos : 0 < ε := by unfold ε; positivity
  have within : (T.card : ℚ) * ε ≤ d := by
    have eq := mul_div_cancel₀ d (show (T.card : ℚ) + 1 ≠ 0 by positivity)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pos.le).trans_eq eq
  choose! L run low good using fun i hi => (cover i hi).protect live cap (start i hi) pos (1 / c)
  let M (p) := c • ∑ i ∈ T, L i p
  have bid : Bid Φ M := (Bid.sum T run).scale (.const c)
  have funds (w) (hw : w ∈ W.atDay n) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right within _) cp.le).trans (paid w hw)
  have can (p) (w) (hw : w ∈ W.atDay n) := affordable (ε := ε) (T := T) (u := u) funds L p w hw
  have floor (p) : Solvent W eval n (next a p (M p)) := fun w hw =>
    (mul_nonneg cp.le (add_nonneg (sum_nonneg fun i hi => low i hi p w hw)
      (Game.save_pos n).le)).trans (can p w hw)
  obtain ⟨p, fit, upper, no⟩ := defend safe bid floor
  refine ⟨p, fit, Safe.smaller ⟨upper, no⟩ ?_⟩
  have bound (i) (hi : i ∈ T) (w) (hw : w ∈ W.atDay n) :
      ε + value (next (u i) p (L i p)) (eval w) ≤ 1 / c := by
    rw [le_div_iff₀' cp]
    have small := single_le_sum (f := fun j => ε + value (next (u j) p (L j p)) (eval w))
      (fun j hj => low j hj p w hw) hi
    exact (mul_le_mul_of_nonneg_left (small.trans
      (le_add_of_nonneg_right (Game.save_pos n).le)) cp.le).trans
        ((can p w hw).trans (upper w hw))
  intro w hw
  rw [carry_value, value_sum]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left
    (sum_le_sum fun i hi => good i hi p (bound i hi) w hw) _) cp.le).trans (can p w hw)

end Announcement

end Rati.LogicalInduction.Compact
