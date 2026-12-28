/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BranchMean
import RatiSLT.SignalLorenz

/-! # When the reward ranking reverses relative to the direct branch

The contribution of the direct branch is ordered by power for every
choice of prior odds. Relative to its posterior mass, a full reward
moment increases or decreases with score according to which side
of the moment order the prior odds fall on.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {x y : ℝ}
open Atom

variable {p q r ρ : ℝ}

theorem branch_rank_iff (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 ≤ p) (hpq : p < q) :
    branchMoment r ρ q (likelihood d a) * branchMoment r ρ p (likelihood d b) ≤
      branchMoment r ρ p (likelihood d a) * branchMoment r ρ q (likelihood d b) ↔
    |score d 0 a| ≤ |score d 0 b| := by
  simp only [branchMoment, div_mul_div_comm]
  rw [div_le_div_iff_of_pos_right
    (mul_pos (mixed_evidence_pos hr hρ d a) (mixed_evidence_pos hr hρ d b))]
  have hd (s : ℝ) : signalDensity 0 s = fun z => |z| ^ s := by
    ext
    simp [signalDensity]
  simpa only [hd] using
    (density_even 0 hp).order_iff (density_even 0 (hp.trans hpq.le)) (d := d) (a := a) (b := b)
      (fun _ _ => density_strict le_rfl hpq)

theorem branch_tie (hp : 0 < p) (r : ℝ) {F : ℝ → ℝ} (hc : Continuous F) :
    fullMoment r p p F = branchMoment r p 0 F := by
  rw [branch_reward hc _ _ hp, div_self hp.ne', sub_self, zero_mul, one_mul, add_zero]

theorem branch_reversal (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 < p)
    (hs : |score d 0 a| < |score d 0 b|) :
    let A := fun z => fullMoment r ρ p (likelihood d z)
    let B := fun z => branchMoment r ρ 0 (likelihood d z)
    (A a * B b < B a * A b ↔ ρ < p) ∧ (B a * A b < A a * B b ↔ p < ρ) := by
  let G := fun z => branchMoment r ρ p (likelihood d z)
  intro A B
  have hl : 0 < B a * G b - G a * B b := by
    rw [sub_pos, ← not_le, mul_comm (B a), mul_comm (G a)]
    exact fun hv => hs.not_ge ((branch_rank_iff hr hρ le_rfl hp).mp hv)
  have he : B a * A b - A a * B b = (1 - ρ / p) * (B a * G b - G a * B b) := by
    unfold A B G
    rw [branch_reward (continuous_likelihood _ _) _ _ hp,
      branch_reward (continuous_likelihood _ _) _ _ hp]
    ring
  rw [← sub_pos, ← sub_neg (a := B a * A b), he, mul_pos_iff_of_pos_right hl,
    mul_neg_iff, sub_pos, div_lt_one hp]
  simp only [hl, hl.not_gt, and_false, and_true, false_or, sub_neg, one_lt_div hp, iff_self,
    and_self]

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {R S : ℕ → ℝ}

theorem branch_lorenz (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hp : 0 ≤ p) (hpq : p < q) :
    PowerLorenz P atTop (branchWeight D Y R S p) (branchWeight D Y R S q)
      (scorePosition D Y (atomSize D (adjustedAtom D R S))) ((p + 1) / 2) ((q + 1) / 2) := by
  have hq := hp.trans hpq.le
  refine ⟨?_, branch_score_law hx hd ht h hs hp, branch_score_law hx hd ht h hs hq⟩
  have hm := (score_tracks hx hd (h.window ht) id (Set.univ : Set ℝ)).measurable
  filter_upwards [(branch_leading hx hd ht h hs hp).1.sampling,
    (branch_leading hx hd ht h hs hq).1.sampling, original_pos h hs, hs, (h.window ht).basic]
    with n hf hg hr hi hn
  refine ⟨hf, hg, hm n, fun ω ω' he => ?_⟩
  unfold scorePosition statistic tilt at he
  rw [div_le_div_iff_of_pos_right (mul_pos zero_lt_two (Real.log_pos hn.1)), sq_le_sq,
    abs_div, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr (root_pos _).ne')] at he
  unfold branchWeight
  rw [mul_mul_mul_comm, mul_mul_mul_comm (R n) (branchReport _ _ _ _ p _ _)]
  exact mul_le_mul_of_nonneg_left ((branch_rank_iff hr.le hi hp hpq).mpr he)
    (mul_nonneg hr.le hr.le)

end

end Rati.SLT.DiscountProbe.Local
