/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SaturatingMoments

/-! # Separating the two features by finite-record tests

Any deterministic positive input sequence tending to zero works.
There is no lower bound on the accumulated squared input.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan BinaryEvidence.HistoryModel
open scoped ENNReal Topology

variable {p y z B : ℝ} {d : ℕ → ℝ}
variable {W : Type*} [MeasurableSpace W] {M : HistoryModel W} {ν : Measure W}
    {P Y : W → ℝ}

/-- The coefficients of orders one and two preserve all the zero
moment equations. This does not require their visibility on a path. -/
theorem coefficient_tests (hP : Measurable P) (hY : Measurable Y)
    (hy : ∀ᵐ w ∂ν, 0 ≤ Y w)
    (hb : ∀ᵐ w ∂ν, |P w| ≤ B ∧ |P w * Y w| ≤ B)
    (hd : Tendsto d atTop (𝓝 0)) (hz : ∀ n, d n ∈ Ioc (0 : ℝ) 1)
    (hm : M.FixedMeans (fun n w => Real.tanh (curve (P w) (Y w) (d n)))) :
    M.Multiplier ν P ∧ M.Multiplier ν (fun w => -(P w * Y w)) := by
  let c := fun (j : ℕ) w => if j = 1 then P w else if j = 2 then -(P w * Y w) else 0
  have hc (j : ℕ) (hj : j ≤ 2) : M.Multiplier ν (c j) := by
    refine hm.coefficient (d := d) (fun i hi => ?_) (fun i hi => ?_)
    · unfold c
      split_ifs
      · exact hP
      · exact (hP.mul hY).neg
      · exact measurable_const
    have hi' := hi.trans hj
    have hp (n : ℕ) := (hz n).1
    interval_cases i
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, div_one]
      refine ⟨⟨1, fun n => .of_forall (hm.bound n)⟩, ?_⟩
      filter_upwards [hy] with w hw
      have ht := (firstRatio_limit (p := P w) hw hd hp).mul hd
      rw [mul_zero] at ht
      exact ht.congr fun n => div_mul_cancel₀ _ (hp n).ne'
    · simp only [c, Finset.range_one, Finset.sum_singleton, zero_ne_one, ↓reduceIte,
        OfNat.zero_ne_ofNat, zero_mul, sub_zero, pow_one, Real.norm_eq_abs]
      refine ⟨⟨B, fun n => ?_⟩, ?_⟩
      · filter_upwards [hb, hy] with w hw hw'
        rw [abs_div, abs_of_pos (hp n), div_le_iff₀ (hp n)]
        exact (tanh_abs_le _).trans ((curve_bound hw' (hp n).le).trans
          (mul_le_mul_of_nonneg_right hw.1 (hp n).le))
      filter_upwards [hy] with w hw
      exact firstRatio_limit hw hd hp
    · simp only [c, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat, zero_mul, pow_one, zero_add,
        Real.norm_eq_abs, OfNat.ofNat_ne_one]
      refine ⟨⟨B ^ 3 + B, fun n => ?_⟩, ?_⟩
      · filter_upwards [hb, hy] with w hw hw'
        exact secondRatio_bound hw' (hz n) hw.1 hw.2
      filter_upwards [hy] with w hw
      exact secondRatio_limit hw hd hp
  exact ⟨hc 1 (by decide), hc 2 le_rfl⟩

theorem separates_coefficients (hP : Measurable P) (hY : Measurable Y)
    (hy : ∀ᵐ w ∂ν, 0 ≤ Y w)
    (hb : ∀ᵐ w ∂ν, |P w| ≤ B ∧ |P w * Y w| ≤ B)
    (hd : Tendsto d atTop (𝓝 0)) (hz : ∀ n, d n ∈ Ioc (0 : ℝ) 1)
    (hm : M.FixedMeans (fun n w => Real.tanh (curve (P w) (Y w) (d n)))) :
    (M.multipliers ν (fun w => (P w, P w * Y w))).SeparatesPoints := by
  obtain ⟨h₁, h₂⟩ := coefficient_tests hP hY hy hb hd hz hm
  intro a b hn
  by_cases h : a.1 = b.1
  · refine ⟨fun p => -p.2, ⟨⟨_, continuous_snd.neg⟩, h₂, rfl⟩, ?_⟩
    exact fun he => hn (Prod.ext h (neg_injective he))
  exact ⟨Prod.fst, ⟨⟨_, continuous_fst⟩, h₁, rfl⟩, h⟩

end Rati.SLT.DiscountProbe.Saturating
