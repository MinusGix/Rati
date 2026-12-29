/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBandWindow
import Rati.LogicalInduction.CompactExistenceShield

/-!
# Encoding the stage of a moving trader by a continuous expression

On the intended answer at each time, a negative order is always
exactly minus the new sale count. Its negative part divided by this
count is a Boolean transition. This lets a fixed sequence of finite
expressions reproduce the adaptive counter, including its dependence
on all earlier prices. No test of an unknown current answer is used.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Band

open Profile (Bits Path)
open Profile.Syntax (Code Feature Legal)
open OpenFrontier Universal.Effective
open Adaptive (Policy)
open Rati.LogicalInduction.Compact.Existence (Admits Prices)
variable {D : Prices} {A : Set ℚ} {P : Path} {u : Bits}
  {k i n : ℕ} {c : ℚ}
open Universal (FiniteCost)
variable {M : ℕ → Set ℚ} {a : ℕ → ℚ} {l r : ℚ}
namespace Counter

open Moving.Gate (sales step rule)
open Diagonal (discount mark orders)
open Diagonal.Game (history quantity)
open Profile.Syntax (code code_eq)
open Existence.Language hiding quantity
variable {σ : Type*} {s : ℕ → ℚ → σ} {b : ℕ → σ}

noncomputable section

def matchPath (s : ℕ → ℚ → σ) (b : ℕ → σ) (P : Path) :=
  ∀ i, s i (discount P i) = b i

def signal (s : ℕ → ℚ → σ) (b : ℕ → σ) (i k : ℕ) : Feature := (step s k i).feature (b i)

theorem readout (agrees : matchPath s b P) (i k) :
    (signal s b i k).eval P = (step s k i).order (discount P i) := by
  rw [signal, ← agrees i]
  exact (step s k i).eval P

def sale (s : ℕ → ℚ → σ) (b : ℕ → σ) (i k : ℕ) : Feature :=
  .mul (.max (signal s b i k).neg (.const 0)) (.const (1 / ((k : ℚ) + 1)))

theorem indicator (agrees : matchPath s b P) (i k) :
    (sale s b i k).eval P =
      if (step s k i).order (discount P i) < 0 then 1 else 0 := by
  simp only [sale, ExpressibleFeature.eval, ExpressibleFeature.eval_neg, readout agrees]
  split
  next h =>
    rw [((step s k i).sell _ h).1, neg_neg, max_eq_left (by positivity)]
    exact mul_div_cancel₀ _ (by positivity)
  next h => rw [max_eq_right (neg_nonpos.mpr (le_of_not_gt h)), zero_mul]

def walk (s : ℕ → ℚ → σ) (b : ℕ → σ) : ℕ → (ℕ → Feature) → Feature
  | 0, t => t 0
  | i + 1, t => walk s b i fun k =>
    .add (t k) (.mul (sale s b i k) ((t (k+1)).sub (t k)))

theorem rank (s : ℕ → ℚ → σ) (b : ℕ → σ) (t : ℕ → Feature)
    (seen : i ≤ n) (bound : ∀ k, (t k).rank ≤ n) : (walk s b i t).rank ≤ n := by
  induction i generalizing t with
  | zero => exact bound 0
  | succ i ih =>
    rw [walk]
    refine ih _ (Nat.le_of_succ_le seen) fun k => ?_
    have valid : (signal s b i k).rank ≤ n :=
      ((step s k i).rank _).trans (Nat.le_of_succ_le seen)
    simp [sale, ExpressibleFeature.rank, ExpressibleFeature.rank_neg,
      ExpressibleFeature.rank_sub, valid, bound]

theorem follows (agrees : matchPath s b P) (i : ℕ) (t : ℕ → Feature) :
    (walk s b i t).eval P = (t (sales s (history P i))).eval P := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [walk, ih, history, Moving.Gate.sales, Diagonal.Game.history_length P]
    simp only [ExpressibleFeature.eval, indicator agrees, ExpressibleFeature.eval_sub]
    split <;> simp

def raw (s : ℕ → ℚ → σ) (b : ℕ → σ) (n : ℕ) : Feature :=
  .mul (.const (1 / 2)) (walk s b n (signal s b n))

theorem legal (s : ℕ → ℚ → σ) (b : ℕ → σ) : Legal (raw s b) :=
  fun n => max_le (Nat.zero_le _) (rank _ _ _ le_rfl fun k => (step s k n).rank _)

theorem raw_eq (agrees : matchPath s b P) (n : ℕ) :
    (raw s b n).eval P = 1 / 2 * quantity (rule s) P n := by
  rw [raw, ExpressibleFeature.eval, follows agrees, readout agrees, quantity, rule,
    Diagonal.Game.history_length]
  rfl

end

end Counter

end Band

end Rati.LogicalInduction.Compact
