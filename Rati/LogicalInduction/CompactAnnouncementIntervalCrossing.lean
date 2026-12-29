/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementEndpoint
import Rati.LogicalInduction.CompactAnnouncementMixtureBounds

/-!
# Crossing between a long order and a short order

On a rational interval an expression need not take the value
zero. A fine grid still supplies arbitrarily small orders on
both sides of a change of sign.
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

namespace Interval

open Game.Replay (Request)
open Endpoint (pay affine)

variable {l h t u z : ℚ} {L : Request Unit} {v : World → Unit → ℚ}
  {x : (Unit → ℚ) → ℚ} {g : Gamble Unit ℚ} {r : Unit → ℚ}

structure Band (l h : ℚ) : Prop where
  left : 0 ≤ l
  le : l ≤ h
  right : h ≤ 1

def menu (l h : ℚ) (_ : ℕ) := {p : Unit → ℚ | l ≤ p () ∧ p () ≤ h}

theorem lip (run : Scalar Unit x) :
    ∃ K : ℚ, 0 ≤ K ∧ ∀ t ∈ Set.Icc (0:ℚ) 1, ∀ u ∈ Set.Icc (0:ℚ) 1,
      |x (pay t) - x (pay u)| ≤ K * |t-u| := by
  obtain ⟨f, rank, eval⟩ := run.compile 0
  refine ⟨f.lip, f.lip_nonneg, fun t ht u hu => ?_⟩
  rw [← eval (fun _ => pay t), ← eval (fun _ => pay u)]
  exact f.abs_eval_sub_le 0 (fun _ _ => ht) (fun _ _ => hu) rank
    (fun _ e => (Nat.not_lt_zero _ e).elim) (abs_nonneg _) (fun _ _ => le_rfl)

theorem switch (f : ℕ → ℚ) (N : ℕ) (pos : 0 < f 0) (neg : f N ≤ 0) :
    ∃ i < N, 0 < f i ∧ f (i+1) ≤ 0 := by
  induction N with
  | zero => exact (pos.not_ge neg).elim
  | succ N ih =>
    rcases le_or_gt (f N) 0 with le | gt
    · obtain ⟨i, hi, ok⟩ := ih le
      exact ⟨i, Nat.lt_succ_of_lt hi, ok⟩
    exact ⟨N, Nat.lt_succ_self _, gt, neg⟩

theorem crossing (band : Band l h) (run : Scalar Unit x)
    (buy : 0 < x (pay l)) (sell : x (pay h) ≤ 0) (pos : 0 < ε) :
    (∃ t ∈ Set.Icc l h, 0 ≤ x (pay t) ∧ x (pay t) ≤ ε) ∧
    (∃ u ∈ Set.Icc l h, -ε ≤ x (pay u) ∧ x (pay u) ≤ 0) := by
  obtain ⟨K, nn, limit⟩ := lip run
  obtain ⟨N, large⟩ := exists_nat_gt (K * (h-l) / ε)
  have np : (0:ℚ) < N :=
    (div_nonneg (mul_nonneg nn (sub_nonneg.mpr band.le)) pos.le).trans_lt large
  let d := (h-l) / (N:ℚ)
  have dn : 0 ≤ d := div_nonneg (sub_nonneg.mpr band.le) np.le
  have eq : N * d = h-l := mul_div_cancel₀ _ np.ne'
  have small : K*d < ε := by
    unfold d
    rw [← mul_div_assoc, div_lt_iff₀ np, mul_comm ε]
    exact (div_lt_iff₀ pos).mp large
  let y (j : ℕ) := l + j*d
  have range (j : ℕ) (hj : j ≤ N) : y j ∈ Set.Icc l h := by
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) dn)
    have le := mul_le_mul_of_nonneg_right (show (j:ℚ) ≤ N by exact_mod_cast hj) dn
    unfold y
    linarith only [eq, le]
  have unit j hj : y j ∈ Set.Icc (0:ℚ) 1 :=
    ⟨band.left.trans (range j hj).1, (range j hj).2.trans band.right⟩
  have left : y 0 = l := by simp [y]
  have right : y N = h := by unfold y; linarith only [eq]
  obtain ⟨i, hi, lower, upper⟩ := switch (fun j => x (pay (y j))) N
    (by rw [left]; exact buy) (by rw [right]; exact sell)
  have near := limit _ (unit i hi.le) _ (unit (i+1) hi)
  have step : y i - y (i+1) = -d := by simp only [y, Nat.cast_add, Nat.cast_one]; ring
  rw [step, abs_neg, abs_of_nonneg dn] at near
  have diff := (abs_le.mp near).2.trans small.le
  exact ⟨⟨_, range i hi.le, lower.le, by linarith only [upper, diff]⟩,
    ⟨_, range (i+1) hi, by linarith only [lower, diff], upper⟩⟩

end Interval

end Announcement

end Rati.LogicalInduction.Compact
