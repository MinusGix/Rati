/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagRebate

/-!
# Charging only actual agreements on the marked rectangle

The reference distribution on the rectangle is the product of the
two marked marginal laws. A charged entry must be a nonsilent
agreement, so its conditional density is exactly 2(1-p).
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

/-- Mark each axis at the frequency threshold θ. Charge a reader
when the announced label has conditional probability at most c. -/
structure Marked (n : Noise) (I J S : Type) [Fintype I] [Fintype J] (θ c : ℝ) where
  T : Labeling n I J S
  left : 0 < width T.E θ
  right : 0 < width T.E.swap θ

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)

abbrev E := F.T.E
abbrev x := width F.E θ
abbrev y := width F.E.swap θ

def swap : Marked n J I S θ c := ⟨F.T.swap,F.right,F.left⟩

def hit (i : I) (j : J) := F.E.d (i,j) = 1 ∧ F.E.x.bit i = F.E.y.bit j

def asks (i : I) (j : J) : ℝ :=
  open scoped Classical in
  if F.hit i j ∧ F.T.prob i (F.T.s (i,j)) ≤ c then 1 else 0

theorem asks_binary (i : I) (j : J) : F.asks i j = 0 ∨ F.asks i j = 1 := by
  unfold asks
  split <;> simp

theorem asks_mem (i : I) (j : J) : F.asks i j ∈ Icc (0 : ℝ) 1 := by
  rcases F.asks_binary i j with e|e <;> simp [e]

theorem asks_one (i : I) (j : J) :
    F.asks i j = 1 ↔ F.hit i j ∧ F.T.prob i (F.T.s (i,j)) ≤ c := by
  simp [asks]

theorem swap_hit (i : I) (j : J) : F.swap.hit j i ↔ F.hit i j :=
  and_congr Iff.rfl eq_comm

def restrict : ProbDist I ℝ where
  prob i := F.T.x.marginal.p i * mark F.E θ i / F.x
  nonneg i := div_nonneg (mul_nonneg (F.T.x.marginal.p.nonneg _) (mark_mem _ _ _).1)
    F.left.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self F.left.ne'

theorem restrict_mean (f : I → ℝ) :
    F.x * F.restrict.expect f = F.T.x.marginal.p.expect (fun i => mark F.E θ i * f i) := by
  rw [ProbDist.expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  change F.x * (_ / F.x) * _ = _
  rw [mul_div_cancel₀ _ F.left.ne',mul_assoc]

def share (i : I) := F.swap.restrict.expect (F.asks i)

theorem share_mem (i : I) : F.share i ∈ Icc (0 : ℝ) 1 :=
  ⟨mean_nonneg _ (fun j => (F.asks_mem i j).1), (F.swap.restrict.expect_mono
    (fun j => (F.asks_mem i j).2)).trans_eq (F.swap.restrict.expect_const 1)⟩

def box (f : I → J → ℝ) := F.x * F.y *
  F.restrict.expect (fun i => F.swap.restrict.expect (f i))

def billed := F.x * F.y * F.restrict.expect F.share
def spread := F.x * F.y * F.restrict.expect (fun i => F.share i * (1-F.share i))
def twice := F.box (fun i j => F.asks i j * F.swap.asks j i)
def neither (i : I) (j : J) := (1 - F.asks i j) * (1 - F.swap.asks j i)
def missed := F.box F.neither

theorem box_nonneg {f : I → J → ℝ} (hf : ∀ i j, 0 ≤ f i j) : 0 ≤ F.box f :=
  mul_nonneg (mul_pos F.left F.right).le
    (mean_nonneg _ (fun i => mean_nonneg _ (hf i)))

theorem billed_nonneg : 0 ≤ F.billed := F.box_nonneg fun i j => (F.asks_mem i j).1

theorem twice_nonneg : 0 ≤ F.twice := F.box_nonneg fun i j =>
  mul_nonneg (F.asks_mem i j).1 (F.swap.asks_mem j i).1

theorem neither_mem (i : I) (j : J) : F.neither i j ∈ Icc (0 : ℝ) 1 := by
  rcases F.asks_binary i j with a|a <;> rcases F.swap.asks_binary j i with b|b <;>
    simp [neither,a,b]

theorem missed_nonneg : 0 ≤ F.missed := F.box_nonneg fun i j => (F.neither_mem i j).1

theorem total : F.billed + F.swap.billed = F.x * F.y + F.twice - F.missed := by
  have e := congrArg (F.x * F.y * ·)
    (collision_total F.restrict F.swap.restrict F.asks F.swap.asks)
  rw [mul_sub,mul_add,mul_add,mul_one] at e
  rw [billed,billed,mul_comm F.swap.x F.swap.y]
  exact e

theorem balance (order : F.billed ≤ F.swap.billed) :
    F.billed ≤ 2 * (F.spread + F.swap.spread) + 3 * F.twice + 2 * F.missed := by
  rw [billed,billed,mul_comm F.swap.x F.swap.y] at order
  have le := le_of_mul_le_mul_left order (mul_pos F.left F.right)
  have e := mul_le_mul_of_nonneg_left (collision_balance F.restrict F.swap.restrict
    F.asks F.swap.asks F.asks_binary F.swap.asks_binary le) (mul_pos F.left F.right).le
  rw [spread,spread,mul_comm F.swap.x F.swap.y]
  unfold billed twice missed box neither share
  rw [show F.swap.swap = F from rfl,show F.swap.y = F.x from rfl,show F.swap.x = F.y from rfl]
  convert e using 1
  ring

/-- Actual charged mass, under the conditional law of this row. -/
theorem mass (i : I) :
    (F.E.cond i).expect (fun j => mark F.E.swap θ j * F.asks i j) =
      2 * (1 - n.p) * F.y * F.share i := by
  rw [mul_assoc,share,show F.y = F.swap.x from rfl,F.swap.restrict_mean,
    ProbDist.expect,ProbDist.expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rcases F.asks_binary i j with a|a
  · simp [a]
  have r : F.E.ratio (i,j) = 2 * (1-n.p) := by
    simp [RareEvent.ratio,cell,((F.asks_one i j).mp a).1.2]
    ring
  rw [RareEvent.cond_eq,r,show F.swap.T.x = F.E.y from rfl,show F.swap.E = F.E.swap from rfl]
  ring

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
