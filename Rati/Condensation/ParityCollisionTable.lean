/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCollision
import Rati.Condensation.ParityFlagUnion

/-!
# Conditional charges in a labeled table

Classify an intersection cell by asking each reader whether the actual
label is a strict majority in its report. We use independent marginals
on the two flagged sets to measure the variation of these decisions.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

/-- A deterministic table with a distinguished label and two nonempty
sets of flagged reports. -/
structure Labeling (n : Noise) (I J S : Type) [Fintype I] [Fintype J] where
  x : Axis I
  y : Axis J
  s : I × J → S
  z : S
  posX : 0 < (RareEvent.away n x y s z).size
  posY : 0 < (RareEvent.away n x y s z).swap.size

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

abbrev E := RareEvent.away n T.x T.y T.s T.z

abbrev law := Axis.table n T.x T.y

def swap : Labeling n J I S := ⟨T.y,T.x,T.s ∘ Prod.swap,T.z,T.posY,T.posX⟩

/-- Conditional law of the right report given a left report. -/
def cond (i : I) : Law J where
  p := T.E.cond i
  pos j := mul_pos (T.y.marginal.pos j) (T.E.ratio_pos (i,j))

def label (i : I) (j : J) := T.s (i,j)

def prob (i : I) (l : S) := (T.cond i).mass (T.label i) l

theorem prob_z (i : I) : T.prob i T.z = 1 - T.E.freq i := by
  rw [RareEvent.freq,← (T.E.cond i).expect_const 1,← ProbDist.expect_sub]
  apply Finset.sum_congr rfl
  intro j _
  by_cases eq : T.s (i,j) = T.z <;> simp [label,cond,E,RareEvent.away,eq]

/-- The reader pays unless the announced label has a strict majority. -/
def pay (i : I) (j : J) := if T.prob i (T.s (i,j)) ≤ 1/2 then (1:ℝ) else 0

theorem pay_binary (i : I) (j : J) : T.pay i j = 0 ∨ T.pay i j = 1 := by
  unfold pay
  split <;> simp

theorem pay_mem (i : I) (j : J) : T.pay i j ∈ Icc (0 : ℝ) 1 := by
  rcases T.pay_binary i j with e|e <;> simp [e]

/-- Marginal law conditioned on the row flag. -/
def marked : ProbDist I ℝ where
  prob i := T.x.marginal.p i * T.E.majority i / T.E.size
  nonneg i := div_nonneg (mul_nonneg (T.x.marginal.p.nonneg _) (T.E.majority_mem _).1)
    T.posX.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self T.posX.ne'

theorem marked_mean (f : I → ℝ) :
    T.E.size * T.marked.expect f = T.x.marginal.p.expect (fun i => T.E.majority i * f i) := by
  rw [ProbDist.expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc]
  change T.E.size * (_ / T.E.size) * _ = _
  rw [mul_div_cancel₀ _ T.posX.ne',mul_assoc]

def fraction (i : I) := T.swap.marked.expect (T.pay i)

theorem fraction_mem (i : I) : T.fraction i ∈ Icc (0 : ℝ) 1 :=
  ⟨mean_nonneg _ (fun j => (T.pay_mem i j).1), (T.swap.marked.expect_mono
    (fun j => (T.pay_mem i j).2)).trans_eq (T.swap.marked.expect_const 1)⟩

/-- Product mass charged to the left reader in the intersection. -/
def charged := T.E.size * T.E.swap.size * T.marked.expect T.fraction

def variation := T.E.size * T.E.swap.size *
  T.marked.expect (fun i => T.fraction i * (1-T.fraction i))

def twice := T.E.size * T.E.swap.size *
  T.marked.expect (fun i => T.swap.marked.expect (fun j => T.pay i j * T.swap.pay j i))

def missed := T.E.size * T.E.swap.size *
  T.marked.expect (fun i => T.swap.marked.expect (fun j => (1-T.pay i j)*(1-T.swap.pay j i)))

theorem charged_nonneg : 0 ≤ T.charged := mul_nonneg (mul_pos T.posX T.posY).le
  (mean_nonneg _ (fun i => (T.fraction_mem i).1))

theorem variation_nonneg : 0 ≤ T.variation := mul_nonneg (mul_pos T.posX T.posY).le
  (mean_nonneg _ (fun i =>
    mul_nonneg (T.fraction_mem i).1 (sub_nonneg.mpr (T.fraction_mem i).2)))

theorem twice_nonneg : 0 ≤ T.twice := mul_nonneg (mul_pos T.posX T.posY).le
  (mean_nonneg _ (fun i => mean_nonneg _ (fun j =>
    mul_nonneg (T.pay_mem i j).1 (T.swap.pay_mem j i).1)))

theorem missed_nonneg : 0 ≤ T.missed := mul_nonneg (mul_pos T.posX T.posY).le
  (mean_nonneg _ (fun i => mean_nonneg _ (fun j =>
    mul_nonneg (sub_nonneg.mpr (T.pay_mem i j).2) (sub_nonneg.mpr (T.swap.pay_mem j i).2))))

theorem total : T.charged + T.swap.charged = T.E.size * T.E.swap.size + T.twice - T.missed := by
  have e := congrArg (T.E.size * T.E.swap.size * ·)
    (collision_total T.marked T.swap.marked T.pay T.swap.pay)
  rw [mul_sub,mul_add,mul_add,mul_one] at e
  rw [charged,charged,mul_comm T.swap.E.size T.swap.E.swap.size]
  exact e

theorem balance (order : T.charged ≤ T.swap.charged) :
    T.charged ≤ 2 * (T.variation + T.swap.variation) + 3 * T.twice + 2 * T.missed := by
  rw [charged,charged,mul_comm T.swap.E.size T.swap.E.swap.size] at order
  have le := le_of_mul_le_mul_left order (mul_pos T.posX T.posY)
  have e := mul_le_mul_of_nonneg_left (collision_balance T.marked T.swap.marked T.pay T.swap.pay
    T.pay_binary T.swap.pay_binary le) (mul_pos T.posX T.posY).le
  rw [variation,variation,mul_comm T.swap.E.size T.swap.E.swap.size]
  unfold charged twice missed fraction
  rw [show T.swap.swap = T from rfl,show T.swap.E.swap.size = T.E.size from rfl,
    show T.swap.E.size = T.E.swap.size from rfl]
  convert e using 1
  ring

/-- Conditional label probabilities give the exact row masses. -/
theorem row_eq (l : S) (i : I) :
    row (piece T.law T.s l) i = T.x.marginal.p i * T.prob i l := by
  rw [row,prob,Law.mass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : T.s (i,j) = l <;> simp [piece,label,e,cond,law,E,RareEvent.cond_eq,
    Axis.table_apply,RareEvent.ratio,RareEvent.away,mul_assoc]

theorem col_eq (l : S) (j : J) :
    col (piece T.law T.s l) j = T.y.marginal.p j * T.swap.prob j l := by
  classical
  refine Eq.trans ?_ (T.swap.row_eq l j)
  apply Finset.sum_congr rfl
  intro i _
  have e : T.swap.law.p (j,i) = T.law.p (i,j) := by
    simp only [law,swap,Axis.table_apply,cell,eq_comm]
    ring
  change (if T.s (i,j) = l then T.law.p (i,j) else 0) =
    if T.s (i,j) = l then T.swap.law.p (j,i) else 0
  rw [e]

theorem given_eq [Finite S] : T.law.given T.s Prod.fst =
    T.x.marginal.p.expect (fun i => (T.cond i).H (T.label i)) := by
  let := Fintype.ofFinite S
  have m (i : I) : T.law.mass Prod.fst i = T.x.marginal.p i := Axis.fst _ _ _ i
  rw [conditional T.law Prod.fst T.s (by intro i; rw [m]; exact T.x.marginal.pos i)]
  simp only [m,← piece_row T.law T.s,row_eq,mul_div_cancel_left₀ _ (T.x.marginal.pos _).ne',
    Law.H_sum,prob,ProbDist.expect]

theorem swap_given : T.swap.law.given T.swap.s Prod.fst = T.law.given T.s Prod.snd :=
  ((Axis.swap n T.x T.y).given T.swap.s Prod.fst).symm

theorem swap_cost : Axis.cost n T.y T.x T.swap.s = Axis.cost n T.x T.y T.s := by
  have a : T.swap.law.given T.swap.s Prod.snd = T.law.given T.s Prod.fst :=
    ((Axis.swap n T.x T.y).given T.swap.s Prod.snd).symm
  have e : T.swap.law.H T.swap.s = T.law.H T.s := ((Axis.swap n T.x T.y).H T.swap.s).symm
  simp only [Axis.cost,show Axis.table n T.y T.x = T.swap.law from rfl,T.swap_given,a,e]
  rw [max_comm (T.law.given T.s Prod.snd),add_right_comm _ (T.law.given T.s Prod.snd)]

end Labeling
end Rati.Condensation.NoisyParity.Masks.Weak
