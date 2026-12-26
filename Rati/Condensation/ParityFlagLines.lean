/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagCells

/-!
# Equality along every row and column

With all three budgets tight, there is no slack for a reader to
distinguish more labels than the two flags require.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

open Priority

private def active (i : I) (j : J) := T.E.marked i || T.E.swap.marked j

private theorem active_factor (err : T.E.error = 0) (i : I) :
    Function.FactorsThrough (T.active i) (T.label i) := by
  have v (j : J) : T.label i j = T.z ↔ T.active i j = false := by
    simp [active,T.silent_iff err]
  intro j l eq
  have e : T.active i j = false ↔ T.active i l = false := by rw [← v,← v,eq]
  generalize T.active i j = b, T.active i l = c at e ⊢
  cases b <;> cases c <;> simp_all

private theorem active_cost (h : High n) (hy : Near n T.E.swap.size) (i : I) :
    binEntropy (T.E.chance i) - T.E.majority i * binEntropy ((1-n.p)*(2*T.E.swap.size)) ≤
      (T.cond i).H (T.active i) := by
  rw [T.E.majority_eq]
  cases a : T.E.marked i with
  | false =>
    rw [show T.active i = T.E.swap.marked by funext j; simp [active,a],Law.H_binary,
      T.marked_mass]
    simp
  | true =>
    rw [show T.active i = fun _ => true by funext j; simp [active,a],Law.H_const,
      ite_eq_left rfl,one_mul,sub_nonpos]
    have hi : (1-n.p)*(2*T.E.swap.size) ≤ 2⁻¹ := by
      linarith only [hy.small h,mul_nonneg n.pos.le T.posY.le]
    have le : T.E.chance i ≤ (1-n.p)*(2*T.E.swap.size) := by
      have e := (T.E.chance_mem i).2
      unfold corr at e
      linarith only [e]
    have pos := T.E.chance_nonneg i
    exact binEntropy_strictMonoOn.monotoneOn ⟨pos,le.trans hi⟩ ⟨pos.trans le,hi⟩ le

variable [Finite S] (h : High n) (hy : Near n T.E.swap.size)
include h hy

/-- Priority rows announce one label in the whole row. In all other rows
it suffices to know whether the opposite report was flagged. -/
theorem first_rows (eq : T.Saturated) (i : I) (j l : J) :
    T.label i j = T.label i l ↔
      (T.E.marked i || T.E.swap.marked j) = (T.E.marked i || T.E.swap.marked l) := by
  have k := T.x.marginal.p.expect_mono (T.active_cost h hy)
  rw [ProbDist.expect_sub,ProbDist.expect_mul_const] at k
  have s := T.E.chance_entropy ((hy.small h).trans (by norm_num))
  rw [show T.E.x = T.x from rfl] at s
  have t := eq.first
  rw [T.given_eq,Priority.left] at t
  unfold side at s
  change _ - T.E.size * _ ≤ _ at k
  have e := expect_tight T.x.marginal.p
    (fun a => (T.cond a).H_mono (T.active_factor eq.exact_union a))
    (by linarith only [k,s,t]) (T.x.marginal.pos i)
  have f := T.active_factor eq.exact_union i
  exact ⟨fun x => f x,fun x => ((T.cond i).H_eq_iff f).mp e x⟩

/-- For the second reader, every row has the partition by the opposite
flag, including at the intersection. -/
theorem second_rows (err : T.E.error = 0) (all : T.charged = T.E.size * T.E.swap.size)
    (cost : T.law.given T.s Prod.fst = side n.p (2 * T.E.swap.size)) (i : I) (j l : J) :
    T.label i j = T.label i l ↔ T.E.swap.marked j = T.E.swap.marked l := by
  have sm (a : I) : (T.cond a).mass T.E.swap.marked true < 1 / 2 := by
    rw [T.marked_mass]
    linarith only [T.E.chance_le a,hy.small h]
  have b (a : I) : binEntropy (T.E.chance a) ≤ (T.cond a).H (T.label a) := by
    rw [← T.marked_mass]
    by_contra! lt
    have eq := paid_partition (T.cond a) (T.label a) T.E.swap.marked (sm a)
      (T.pays_flag err all a) lt.le
    exact lt.ne (((T.cond a).H_congr eq).trans ((T.cond a).H_binary _))
  rw [T.given_eq] at cost
  have e := expect_tight T.x.marginal.p b
    (cost.trans_le (T.E.chance_entropy ((hy.small h).trans (by norm_num)))) (T.x.marginal.pos i)
  exact paid_partition (T.cond i) (T.label i) T.E.swap.marked (sm i)
    (T.pays_flag err all i) (by rw [T.marked_mass,e]) j l

end Labeling
end Rati.Condensation.NoisyParity.Masks.Weak
