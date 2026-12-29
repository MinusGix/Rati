/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenDisagreement
import Rati.Learning.BinaryRecovery

/-!
# The two conditional laws of an arbitrary frozen label

Condition on agreement or disagreement before the population
bias is chosen. This reduces the cost of obtaining fresh
disagreement bits to two numbers on the original label alphabet.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader
open SampleConversion Filter Topology Channel.MixtureBudget CountSimulation

open SampleConversion.BinarySource

variable {U V Y : Type} [Fintype U] [Fintype V] [Fintype Y]

theorem disagreement_range : BiasRange disagreements 0 (1 / 2) := by
  refine ⟨le_rfl,by norm_num,by norm_num,fun x => ?_,fun p hp => ?_⟩
  · rw [yes]
    exact ⟨x.pos.le,x.small.le⟩
  exact ⟨⟨p,hp.1,hp.2⟩,yes _⟩

/-- Generate the pair and both independent private draws conditional
on the disagreement indicator, before specifying the noise. -/
def conditional (μ : Law U) (ν : Law V) : Channel Bool (World U V) ℝ where
  kernel j := {
    prob := fun w => if xor w.1.1 w.2.1 = j then μ.p w.1.2 * ν.p w.2.2 / 2 else 0
    nonneg := by
      intro w
      split
      · exact (half_pos (mul_pos (μ.pos _) (ν.pos _))).le
      exact le_rfl
    sum_eq_one := by
      cases j <;> norm_num [Fintype.sum_prod_type,← Finset.sum_div,← Finset.mul_sum,
        ν.p.sum_eq_one,μ.p.sum_eq_one] }

variable (μ : Law U) (ν : Law V)

theorem restore_world (x : Noise) : (conditional μ ν).comp disagreements x = (law x μ ν).p := by
  ext w
  rcases w with ⟨⟨i,u⟩,⟨j,v⟩⟩
  cases i <;> cases j <;>
    simp [Channel.comp_apply,conditional,yes,no,law_apply,cell] <;> ring

open Classical in
def rows (s : World U V → Y) := (Channel.ofDet s).comp (conditional μ ν)

theorem measured (s : World U V → Y) :
    record (fun x => law x μ ν) s = (rows μ ν s).comp disagreements := by
  classical
  rw [rows,Channel.comp_assoc]
  ext x y
  rw [Channel.comp_apply,restore_world,record_apply,Law.mass]
  simp [mul_ite,eq_comm]

theorem rows_zero (s : World U V → Y) (j : Bool) (y : Y) :
    rows μ ν s j y = 0 ↔ ∀ w, s w = y → xor w.1.1 w.2.1 ≠ j := by
  classical
  rw [rows, Channel.comp_apply, Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg ((conditional μ ν j).nonneg i) ((Channel.ofDet (R:=ℝ) s i).nonneg _))]
  simp only [Finset.mem_univ,true_implies]
  refine forall_congr' fun w => ?_
  have hp := (half_pos (mul_pos (μ.pos w.1.2) (ν.pos w.2.2))).ne'
  by_cases hs : s w = y <;> by_cases h : xor w.1.1 w.2.1 = j <;>
    simp [conditional,h,hs,hp,eq_comm (a:=y) (b:=s w)]

/-- The two test numbers. The first is the probability, conditional
on disagreement, of a public label that agreement cannot produce. -/
def yieldRate (K : Channel Bool Y ℝ) :=
  min (certified K true) ((K false).triangular (K true) / 2)

theorem reading_cost (K : Channel Bool Y ℝ) {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Vanishing (K.comp disagreements) disagreements M N ↔
      K false ≠ K true ∧
        if 0 < yieldRate K then AtLeast M N (1 / yieldRate K) else Superquadratic M N := by
  have he : yieldRate K = min (fraction K 0) (fraction K (1/2)) := by
    rw [fraction_zero, fraction_half, yieldRate]
  rw [he]
  exact disagreement_range.recovery K hn

/-- Exact for any fixed one-pair public label, with no optimality
or reconstruction requirement. -/
theorem label_cost (s : World U V → Y) {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    let K := rows μ ν s
    Vanishing (record (fun x => law x μ ν) s) disagreements M N ↔
      K false ≠ K true ∧
        if 0 < yieldRate K then AtLeast M N (1 / yieldRate K) else Superquadratic M N := by
  rw [measured μ ν s]
  exact reading_cost _ hn

end Rati.Condensation.NoisyParity.Masks.Frozen
