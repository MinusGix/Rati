/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PowerEntropy
import RatiSLT.CenteredReport

/-! # The sharp curve for the centered logarithmic contrast

Taking a small positive power first gives a bound uniform over rules.
Approximating the entropy function then handles moving cutoffs, with
no need for an interchange of differentiation and a posterior limit.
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
variable {ε : ℝ}

def gainCut (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (R S : ℕ → ℝ)
    (n : ℕ) (b : ℝ) :=
  belowScore (scorePosition D Y (atomSize D (adjustedAtom D R S)) n) (b ^ 2)

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem logContrast_upper (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      logContrast P D Y R S n u ≤
        Real.negMulLog (weightedMean P u (branchWeight D Y R S 0 n)) + ε := by
  let a := ε / 4
  have ha : 0 < a := by unfold a; positivity
  have hl := branch_lorenz hx hd ht h hs le_rfl ha
  have hm := hl.lower (show 0 < a * (a * (a + 1)) by positivity)
  simp only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num), zero_add, div_one] at hm
  filter_upwards [logContrast_power hx hd ht h hs ha, hl.order, hm] with n hh ho hi u hu
  let b := weightedMean P u (branchWeight D Y R S 0 n)
  have hn := (power_entropy ha (ho.first.mem hu)).1
  have hv : (b - weightedMean P u (branchWeight D Y R S a n)) / (a * (a + 1)) ≤
      powerDeficit a b / (a * (a + 1)) + a := by
    rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
    unfold powerDeficit b
    linarith only [hi u hu]
  have h₁ := (abs_lt.mp (hh u hu)).2
  have h₂ : 3 * a ≤ ε := by unfold a; linarith only [he]
  unfold b at hv
  linarith only [h₁, h₂, hv, hn]

theorem branch_cut_uniform (hp : 0 < p) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ Icc (0 : ℝ) 1,
      let u := gainCut D Y R S n b
      Retention u ∧ |weightedMean P u (branchWeight D Y R S 0 n) - b| < ε ∧
        |weightedMean P u (branchWeight D Y R S p n) - b ^ (p + 1)| < ε := by
  have hl := branch_lorenz hx hd ht h hs le_rfl hp
  have hm := hl.threshold_uniform he
  simp only [div_div_div_cancel_right₀ (show (2 : ℝ) ≠ 0 by norm_num), zero_add, div_one,
    inv_div, Real.rpow_two] at hm
  filter_upwards [hl.order, hm] with n ho hi b hb
  let Z := scorePosition D Y (atomSize D (adjustedAtom D R S)) n
  have hG : MeasurableSet {ω | Z ω ≤ b ^ 2} := measurableSet_le ho.measurable measurable_const
  refine ⟨Retention.below ho.measurable _, ?_⟩
  dsimp only [gainCut, belowScore]
  rw [← massShare_eq _ _ hG, ← massShare_eq _ _ hG]
  exact hi b hb

theorem logContrast_cut (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ b ∈ Icc (0 : ℝ) 1,
      |logContrast P D Y R S n (gainCut D Y R S n b) - Real.negMulLog b| < ε := by
  let a := ε / 10
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [logContrast_power hx hd ht h hs ha,
    branch_cut_uniform hx hd ht h hs ha (show 0 < a * (a * (a + 1)) by positivity)]
    with n hh hi b hb
  let u := gainCut D Y R S n b
  let B := weightedMean P u (branchWeight D Y R S 0 n)
  let A := weightedMean P u (branchWeight D Y R S a n)
  obtain ⟨hu, hc⟩ := hi b hb
  have hv : |(B - A) / (a * (a + 1)) - powerDeficit a b / (a * (a + 1))| < 2 * a := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < a * (a + 1)),
      div_lt_iff₀ (by positivity), powerDeficit, abs_lt]
    constructor <;> linarith only [(abs_lt.mp hc.1).1, (abs_lt.mp hc.1).2,
      (abs_lt.mp hc.2).1, (abs_lt.mp hc.2).2]
  have hg : |logContrast P D Y R S n u - (B - A) / (a * (a + 1))| < 2 * a := hh u hu
  have hn := power_entropy ha hb
  have h₁ : 9 * a < ε := by unfold a; linarith only [he]
  change |logContrast P D Y R S n u - Real.negMulLog b| < ε
  rw [abs_lt]
  constructor <;> linarith only [h₁, hn.1, hn.2, (abs_lt.mp hv).1, (abs_lt.mp hv).2,
    (abs_lt.mp hg).1, (abs_lt.mp hg).2]

theorem logContrast_mem (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      |logContrast P D Y R S n u| ≤ Real.exp (-1) + ε := by
  filter_upwards [logContrast_upper hx hd ht h hs he,
    (branch_leading hx hd ht h hs le_rfl).1.sampling] with n hn hf u hu
  have hh (v : Ω → ℝ) (hv : Retention v) :=
    (hn v hv).trans (add_le_add (entropy_max (hf.mem hv).1) le_rfl)
  have hl := hh _ hu.compl
  rw [logContrast, hf.centered_compl hu (logReport_integrable (hx n) R S), neg_div] at hl
  exact abs_le.mpr ⟨neg_le.mp hl, hh u hu⟩

end Rati.SLT.DiscountProbe.Local
