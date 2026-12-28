/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordRounding

/-! # Vary a subset of the choices when rounding a rule

Fixing the other choices leaves independent Boltzmann probabilities
for the free ones. Conditional on each fixed part of the record, a
completion has probability at most q to the power of the block size.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Irrationality Rati.Learning MeasureTheory Set ProductModel Atom Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {r ρ p z : ℝ}
variable [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ι → Ω → Bool} {U : (ι → Bool) → ℝ}
variable {I : Finset ι}

def recordSplit (I : Finset ι) :
    (ι → Bool) ≃ ({i // i ∉ I} → Bool) × (I → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ I) (fun _ => Bool)).trans (Equiv.prodComm _ _)

theorem likelihood_split (I : Finset ι) (d : ι → ℝ)
    (x : {i // i ∉ I} → Bool) (y : I → Bool) (z : ℝ) :
    likelihood d ((recordSplit I).symm (x, y)) z =
      likelihood (fun i : I => d i) y z * likelihood (fun i : {i // i ∉ I} => d i) x z := by
  have hh (a : ι → Bool) : likelihood d a z =
      likelihood (fun i : I => d i) ((recordSplit I) a).2 z *
        likelihood (fun i : {i // i ∉ I} => d i) ((recordSplit I) a).1 z := by
    unfold likelihood
    convert (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ I)
      (fun i => choice (d i * z) (a i))).symm using 2
    · congr 1
      ext
      simp
    · rfl
  rw [hh, Equiv.apply_symm_apply]

theorem block_bound (hd : ∀ i, |d i| ≤ 1) (I : Finset ι) (x : {i // i ∉ I} → Bool) :
    BlockBound d (fun y => (recordSplit I).symm (x, y)) (actionCap ^ I.card) := by
  intro z hz y
  have hh := whole_bound (d := fun i : I => d i) (fun i => hd i) z hz y
  simp only [likelihood_split, ← Finset.sum_mul, ← mul_assoc]
  rw [Fintype.card_coe] at hh
  exact mul_le_mul_of_nonneg_right hh (likelihood_pos _ _ _).le

def blockRound (I : Finset ι) (d : ι → ℝ) (U : (ι → Bool) → ℝ) :=
  roundBlocks (recordSplit I) (fun a => |score d 0 a|) U

omit [MeasurableSpace Ω] in
theorem blockRound_binary (I : Finset ι) (d : ι → ℝ) (Y : ι → Ω → Bool) (U : (ι → Bool) → ℝ) :
    BinaryRule (onRecord Y (blockRound I d U)) := fun _ => roundBlocks_binary _ _ _ _

theorem blockRound_valid (hx : IsProbeSample P d z Y) (I : Finset ι) (U : (ι → Bool) → ℝ) :
    Retention (onRecord Y (blockRound I d U)) :=
  ⟨(measurable_of_finite _).comp hx.joint_law.measurable, (blockRound_binary I d Y U).unit⟩

theorem blockRound_error (hx : IsProbeSample P d 0 Y)
    (hu : ∀ x, U x ∈ Icc (0 : ℝ) 1) {f : (ι → Bool) → ℝ}
    (hf : ∀ a, 0 < f a)
    (ho : ∀ a b, |score d 0 a| ≤ |score d 0 b| → f a ≤ f b)
    (hm : ∀ x y, f ((recordSplit I).symm (x, y)) ≤
      actionCap ^ I.card * ∑ b, f ((recordSplit I).symm (x, b))) :
    |weightedMean P (onRecord Y U) (onRecord Y f) -
      weightedMean P (onRecord Y (blockRound I d U)) (onRecord Y f)| ≤
        actionCap ^ I.card / 2 := by
  rw [fair_share hx, fair_share hx]
  exact roundBlocks_error (recordSplit I) (Z := fun a => |score d 0 a|) hu (fun x => (hf x).le)
    (Finset.sum_pos (fun _ _ => hf _) Finset.univ_nonempty) ho (pow_nonneg actionCap_mem.1.le _) hm

variable (hx : IsProbeSample P d 0 Y) (hd : ∀ i, |d i| ≤ 1)
    (hu : ∀ x, U x ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
include hx hd hu hr hρ

theorem block_signal (I : Finset ι) (hp : 0 ≤ p) :
    let f := onRecord Y (fun a => signalMoment r ρ p (likelihood d a))
    |weightedMean P (onRecord Y U) f - weightedMean P (onRecord Y (blockRound I d U)) f| ≤
      actionCap ^ I.card / 2 :=
  blockRound_error hx hu
    (fun _ => signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hρ hp)
    (fun _ _ => signalMoment_mono hr hρ hp)
    (fun x => (block_bound hd I x).signal_atom (pow_nonneg actionCap_mem.1.le _) hr hρ hp)

theorem block_reward (I : Finset ι) (hp : 0 < p) :
    let f := onRecord Y (fun a => fullMoment r ρ p (likelihood d a))
    |weightedMean P (onRecord Y U) f - weightedMean P (onRecord Y (blockRound I d U)) f| ≤
      actionCap ^ I.card / 2 :=
  blockRound_error hx hu
    (fun _ => (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _) hρ hp hr).1)
    (fun _ _ => fullMoment_mono hr hρ hp)
    (fun x => (block_bound hd I x).reward_atom (pow_nonneg actionCap_mem.1.le _) hr hρ hp)

end Rati.SLT.DiscountProbe.Local
