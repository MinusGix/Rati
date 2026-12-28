/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RoundingScale
import RatiSLT.GuardEquality

/-! # Deterministic guard for unknown latent odds

Round over a logarithmic number of choices in each record. This
works even when no single cutoff can attain the guarantee. Both
the limiting constant and the characterization of equality survive.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {b k : ℝ} {U : ℕ → Ω → ℝ}
variable {n : ℕ}
variable {T : (n : ℕ) → (Fin n → Bool) → ℝ}

def guardTable (D : Design) (R : ℕ → ℝ) (p : ℝ) (n : ℕ) : (Fin n → Bool) → ℝ :=
  let Z := fun a => tilt (D n) a ^ 2 / (2 * Real.log (atomSize D R n))
  mixRule (belowScore Z (robustShare p ^ 2)) (softCut Z) (guardRate D n)

def binaryGuard (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R : ℕ → ℝ) (p : ℝ) := roundedRule D p Y (guardTable D R p)

theorem guardTable_unit (D : Design) (R : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    ∀ x, guardTable D R p n x ∈ Icc (0 : ℝ) 1 := by
  have hm := measurable_of_finite (fun a => tilt (D n) a ^ 2 / (2 * Real.log (atomSize D R n)))
  exact ((Retention.below hm _).mixRule (Retention.softCut hm) (clipUnit_mem _)).unit

omit [IsProbabilityMeasure P] in
theorem binaryGuard_valid (hx : IsProbeSample P (D n) 0 (Y n)) (R : ℕ → ℝ) (p : ℝ) :
    Retention (binaryGuard D Y R p n) ∧ BinaryRule (binaryGuard D Y R p n) :=
  ⟨blockRound_valid hx _ _, blockRound_binary _ _ _ _⟩

omit [IsProbabilityMeasure P] in
theorem binaryGuard_error (hx : IsProbeSample P (D n) 0 (Y n)) (hd : ∀ i, |D n i| ≤ 1)
    (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hp : 0 < p) :
    |decisionGap P D Y R S p n (guardedCut D Y R p n) -
      decisionGap P D Y R S p n (binaryGuard D Y R p n)| ≤ actionCap ^ roundingSize D p n :=
  round_gap hx hd (T := guardTable D R p) (guardTable_unit D R p n) hr hs hp

omit [IsProbabilityMeasure P] in
theorem binaryGuard_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    Tendsto (fun n => decisionGap P D Y R S p n (guardedCut D Y R p n) / priceUnit D R p n -
      decisionGap P D Y R S p n (binaryGuard D Y R p n) / priceUnit D R p n)
        atTop (𝓝 0) :=
  round_gap_limit hx hd ht hv hp hs (T := guardTable D R p)
    (Eventually.of_forall (guardTable_unit D R p))

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Tendsto (atomSize D (adjustedAtom D R S)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    {K : ℝ} (hK : 0 < K)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n))) (hp : 0 < p)
include hx hd ht hg hs hK hu hp

theorem binary_guarantee (hc : c < leastGap p) :
    ∀ᶠ n in atTop,
      c < decisionGap P D Y R S p n (binaryGuard D Y R p n) / priceUnit D R p n ∧
      decisionGap P D Y R S p n (binaryGuard D Y R p n) ≤ rewardDistance P D Y R S p n := by
  obtain ⟨a, ha, ha'⟩ := exists_between hc
  obtain ⟨hv, h⟩ := polynomial_atoms ht hg hs hu
  have hh := binaryGuard_limit hx hd ht hv hs hp
  have he := reward_tradeoff hx hd ht h hs hp
  filter_upwards [guarded_guarantee hx hd ht hg hs hK hu hp ha',
    hh.eventually (gt_mem_nhds (sub_pos.mpr ha)), he.first, he.second] with n hn hi hf h₂
  exact ⟨by linarith only [hn.1, hi], hf.le_tv h₂ (binaryGuard_valid (hx n) R p).1⟩

theorem binary_sharp_iff :
    Tendsto (fun n => decisionGap P D Y R S p n (binaryGuard D Y R p n) /
      priceUnit D R p n) atTop (𝓝 (leastGap p)) ↔
    Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 (leastPrice p)) := by
  have hv := (polynomial_atoms ht hg hs hu).1
  have hh := binaryGuard_limit hx hd ht hv hs hp
  rw [← guarded_sharp_iff hx hd ht hg hs hK hu hp]
  constructor
  · intro hl
    simpa only [sub_add_cancel, zero_add] using hh.add hl
  intro hl
  simpa only [sub_sub_cancel, sub_zero] using hl.sub hh

end Rati.SLT.DiscountProbe.Local
