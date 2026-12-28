/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LorenzTV
import Rati.Learning.ReportContrast
import RatiSLT.BranchOrder

/-! # An exact signed shift of record shares

Every normalized reward share lies on the line through the direct
branch shares of powers zero and p. Its coordinate may be negative.
Tracking it gives relative accuracy even as the three laws coalesce.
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

def branchShift (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R S : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  (1 - S n / p) * (∫ ω, branchWeight D Y R S p n ω ∂P) /
    (R n * ∫ ω, fullReport D Y R S p n ω ∂P)

omit [MeasurableSpace Ω] in
theorem branch_affine {n : ℕ} (hr : 0 < R n) (hp : 0 < p)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (D : Design) (S : ℕ → ℝ) (ω : Ω) :
    fullReport D Y R S p n ω = S n / p / R n * branchWeight D Y R S 0 n ω +
      (1 - S n / p) / R n * branchWeight D Y R S p n ω := by
  unfold fullReport branchWeight branchReport
  rw [branch_reward (continuous_likelihood _ _) _ _ hp, ← mul_assoc, ← mul_assoc,
    div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne']

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem branch_change (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let B := branchWeight D Y R S 0 n
      let G := branchWeight D Y R S p n
      let A := fullReport D Y R S p n
      let z := branchShift P D Y R S p n
      (∀ u : Ω → ℝ, Retention u → weightedMean P u A - weightedMean P u B =
        z * (weightedMean P u G - weightedMean P u B)) ∧
      reportTV P A B = |z| * reportTV P G B := by
  filter_upwards [original_pos h hs, hs, (branch_leading hx hd ht h hs le_rfl).1.sampling,
    (branch_leading hx hd ht h hs hp.le).1.sampling] with n hr hi hf hg
  have ha := reward_weight (hx n) hr.le hi hp.le
  have he := branch_affine hr hp Y D S
  have hv : branchShift P D Y R S p n =
      (1 - S n / p) / R n * (∫ x, branchWeight D Y R S p n x ∂P) /
        (∫ x, fullReport D Y R S p n x ∂P) := by
    rw [branchShift, div_mul_eq_mul_div, div_div]
  dsimp only
  rw [hv]
  exact ⟨fun _ hu => hf.linear_change ha hg he hu, hf.linear_tv ha hg he⟩

theorem branch_change_events (hp : 0 < p) :
    ∀ᶠ n in atTop, ∀ E : Set Ω, MeasurableSet E →
      massShare P (fullReport D Y R S p n) E - massShare P (branchWeight D Y R S 0 n) E =
      branchShift P D Y R S p n *
        (massShare P (branchWeight D Y R S p n) E - massShare P (branchWeight D Y R S 0 n) E) := by
  filter_upwards [branch_change hx hd ht h hs hp] with n hn E hm
  simp only [massShare_eq P _ hm]
  exact hn.1 _ (Retention.event hm)

/-- The multiplicative remainder still works at exact zeros of the leading term. -/
theorem branch_profile (hp : 0 < p) :
    let w := cutoffWidth D (adjustedAtom D R S)
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 1) ∧ ∀ᶠ n in atTop, branchShift P D Y R S p n =
      (p - S n) * w n ^ p / (p * w n ^ p + (p + 1) * S n) * e n := by
  intro w
  have he := (branch_equivalent hx hd ht h hs hp.le).div
    (full_equivalent hx hd ht h hs hp) one_ne_zero
  rw [div_one] at he
  refine ⟨_, he, ?_⟩
  filter_upwards [cutoff_valid ht h hs, hs, original_pos h hs] with n hw hi hr
  have hw' : 0 < w n := hw.1.1
  have ha := (reward_weight (hx n) hr.le hi hp.le).pos
  let A := R n * ∫ ω, fullReport D Y R S p n ω ∂P
  let B := ∫ ω, branchWeight D Y R S p n ω ∂P
  have hA : 0 < A := mul_pos hr ha
  change (1 - S n / p) * B / A = _ * (B / (w n * (w n ^ p / (p + 1))) /
    (A / (w n * (w n ^ p / (p + 1) + S n / p))))
  field_simp

theorem branch_shift_limit (hp : 0 < p) (hc : 0 < c) (hl : Tendsto S atTop (𝓝 c))
    {a : ℕ → ℝ} {d : ℝ} (ha : Tendsto (fun n => (p - S n) / a n) atTop (𝓝 d)) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => branchShift P D Y R S p n / (a n * w n ^ p))
      atTop (𝓝 (d / ((p + 1) * c))) := by
  intro w
  obtain ⟨e, he, he'⟩ := branch_profile hx hd ht h hs hp
  have hw := (cutoffWidth_zero ht h).rpow_const (Or.inr hp.le)
  have hh := (hw.const_mul p).add (hl.const_mul (p + 1))
  rw [Real.zero_rpow hp.ne', mul_zero, zero_add] at hh
  have hv := (ha.div hh (by positivity)).mul he
  rw [mul_one] at hv
  refine hv.congr' ?_
  filter_upwards [he', cutoff_valid ht h hs] with n hn hn'
  rw [hn]
  have hp' : 0 < w n ^ p := Real.rpow_pos_of_pos hn'.1.1 p
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv]
  have hx' := mul_inv_cancel₀ hp'.ne'
  linear_combination
    -((p - S n) * (a n)⁻¹ * (p * w n ^ p + (p + 1) * S n)⁻¹ * e n) * hx'

theorem branch_shift (hp : 0 < p) (hc : 0 < c) (hl : Tendsto S atTop (𝓝 c)) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => branchShift P D Y R S p n / w n ^ p)
      atTop (𝓝 ((p - c) / ((p + 1) * c))) := by
  simpa only [one_mul] using
    branch_shift_limit hx hd ht h hs hp hc hl (a := fun _ => 1)
      (by simpa only [div_one] using hl.const_sub p : Tendsto _ atTop (𝓝 (p - c)))

end Rati.SLT.DiscountProbe.Local
