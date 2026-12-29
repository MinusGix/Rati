/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementClearing
import Rati.LogicalInduction.Foundations

/-!
# Market clearing on a finite set of payoff profiles

Given a price response rule, take a probability distribution on
the profiles and evaluate it at the induced mean prices. The
profit at each profile is excess demand on that outcome. Its
weighted sum vanishes exactly. Rational Gale–Nikaido–Debreu
therefore gives a mixture with arbitrarily small maximum gain.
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

namespace Mixtures

open Game.Replay (Request)
open Rati.Math.Sperner (InSimplex)

variable {A : Set (Φ → ℚ)} {L : Request Φ} {F : Finset Φ}
  {k : ℕ} {α β : Fin (k + 1) → ℚ} {u : Fin (k + 1) → Φ → ℚ}

def mean (u : Fin (k + 1) → Φ → ℚ) (α : Fin (k + 1) → ℚ) : Φ → ℚ :=
  fun j => ∑ i, α i * u i j

def hull (s : Set World) (eval : World → Φ → ℚ) : Set (Φ → ℚ) :=
  {r | ∃ (k : ℕ) (f : Fin (k + 1) → World) (α : Fin (k + 1) → ℚ),
    (∀ i, f i ∈ s) ∧ InSimplex α ∧ mean (eval ∘ f) α = r}

def gain (L : Request Φ) (p t : Φ → ℚ) :=
  Universal.value t (L p) - Universal.value p (L p)

theorem bounded_average {x : Fin (k + 1) → ℚ} (dist : InSimplex α) (cap : ∀ i, x i ≤ c) :
    ∑ i, α i * x i ≤ c := by
  calc
    _ ≤ ∑ i, α i * c := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (cap i) (dist.1 i)
    _ = c := by rw [← sum_mul, dist.2, one_mul]

theorem box_of_dist (dist : InSimplex α) : α ∈ box _ :=
  fun i => ⟨dist.1 i, (single_le_sum (fun j _ => dist.1 j) (mem_univ i)).trans_eq dist.2⟩

theorem average (q : Portfolio Φ ℚ) (u : Fin (k + 1) → Φ → ℚ) (α : Fin (k + 1) → ℚ) :
    Universal.value (mean u α) q = ∑ i, α i * Universal.value (u i) q := by
  simp only [Universal.value, Finsupp.sum, mean, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm ..

theorem average_gain (L : Request Φ) (p : Φ → ℚ) (u : Fin (k + 1) → Φ → ℚ)
    (dist : InSimplex α) : gain L p (mean u α) = ∑ i, α i * gain L p (u i) := by
  simp only [gain, average, mul_sub, sum_sub_distrib, ← sum_mul, dist.2, one_mul]

theorem walras (L : Request Φ) (u : Fin (k + 1) → Φ → ℚ) (dist : InSimplex α) :
    ∑ i, α i * gain L (mean u α) (u i) = 0 := by
  rw [← average_gain _ _ _ dist, gain, sub_self]

theorem affine_mean (u : Fin (k + 1) → Φ → ℚ) : Translation.Affine (mean u) := by
  intro j
  let term (i : Fin (k + 1)) : Gamble (Fin (k + 1)) ℚ := (0, Finsupp.single i (u i j))
  refine ⟨∑ i, term i, fun p => ?_⟩
  rw [value_sum]
  refine sum_congr rfl fun i _ => ?_
  change 0 + Universal.value p (Finsupp.single i (u i j)) = p i * u i j
  rw [zero_add, Universal.value_single, mul_comm]

theorem profit (bid : Bid Φ L) (u : Fin (k + 1) → Φ → ℚ) (i) :
    Scalar (Fin (k + 1)) (fun α => gain L (mean u α) (u i)) :=
  (affine_mean u).scalar ((bid.pay (u i)).sub bid.cost)

theorem clears_finite (bid : Bid Φ L) (u : Fin (k + 1) → Φ → ℚ) (pos : 0 < ε) :
    ∃ α, InSimplex α ∧ ∀ i, gain L (mean u α) (u i) ≤ ε := by
  choose z rank eq using fun i => (profit bid u i).compile 0
  let Z α i := gain L (mean u α) (u i)
  have read (i α) : (z i).eval (fun _ => α) = Z α i := eq i _
  have nn (i) (_ : i ∈ univ) := (z i).lip_nonneg
  refine Foundations.gale_nikaido_debreu_rat k Z (fun α h => (walras L u h).le)
    (∑ i, (z i).bound) ?_ (∑ i, (z i).lip) (sum_nonneg nn) ?_ pos
  · intro α h i
    rw [← read]
    exact ((z i).abs_eval_le_bound (fun _ => box_of_dist h)).trans
      (single_le_sum (fun j _ => (z j).bound_nonneg) (mem_univ i))
  intro α β ha hb δ close i
  have dp := (abs_nonneg _).trans (close i)
  rw [← read, ← read]
  exact ((z i).abs_eval_sub_le 0 (fun _ => box_of_dist ha) (fun _ => box_of_dist hb)
    (rank i) (fun _ h => (Nat.not_lt_zero _ h).elim) dp (fun j _ => close j)).trans
    (mul_le_mul_of_nonneg_right (single_le_sum nn (mem_univ i)) dp)

end Mixtures

end Announcement

end Rati.LogicalInduction.Compact
