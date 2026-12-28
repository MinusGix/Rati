/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedCurves

/-! # When the evidence adjustment preserves the original score scale -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory

def adjustment (D : Design) (S : ℕ → ℝ) (n : ℕ) := 1 + S n * allowance (time (D n))

theorem adjustment_pos {n : ℕ} (hs : 0 ≤ S n) (D : Design) : 0 < adjustment D S n :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hs (allowance_pos _).le)

theorem log_adjustment (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => Real.log (adjustment D (fun _ => 1) n) /
      Real.log (root (D n))) atTop (𝓝 0) := by
  let c := 1 + Real.exp (1 / 2)
  let L := fun n => Real.log (root (D n))
  have hl : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_sqrt_atTop.comp (time_top (n := id) ht))
  have he (n) : adjustment D (fun _ => 1) n = L n + c := by
    rw [adjustment, allowance, one_mul]
    simp only [L, root, Real.log_sqrt (time_pos _).le, c]
    ring
  have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right _ c hl)).mul
    (((tendsto_const_nhds (x := c)).div_atTop hl).const_add 1)
  rw [zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  have hc : 0 < c := by unfold c; positivity
  rw [he]
  change Real.log (L n + c) / (L n + c) * (1 + c / L n) = Real.log (L n + c) / L n
  rw [one_add_div hn.ne', ← mul_div_assoc, div_mul_cancel₀ _ (by positivity)]

theorem DominantAtom.adjusted (h : DominantAtom D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (he : Tendsto (fun n => Real.log (adjustment D S n) / Real.log (atomSize D R n))
      atTop (𝓝 0)) :
    DominantAtom D (adjustedAtom D R S) ∧
    Tendsto (fun n => Real.log (atomSize D (adjustedAtom D R S) n) /
      Real.log (atomSize D R n)) atTop (𝓝 1) := by
  have hl := Real.tendsto_log_atTop.comp h.grows
  have hu := h.grows.eventually (eventually_gt_atTop 1)
  let V := adjustedAtom D R S
  have hh : Tendsto (fun n => Real.log (atomSize D V n) / Real.log (atomSize D R n))
      atTop (𝓝 1) := by
    have hm := he.const_sub 1
    rw [sub_zero] at hm
    refine hm.congr' ?_
    filter_upwards [hu, hs] with n hn hi
    have ha : atomSize D V n = atomSize D R n / adjustment D S n :=
      (mul_div_assoc _ _ _).symm
    rw [ha, Real.log_div (zero_lt_one.trans hn).ne' (adjustment_pos hi _).ne',
      one_sub_div (Real.log_pos hn).ne']
  refine ⟨⟨?_, ?_⟩, hh⟩
  · have hv := (hh.pos_mul_atTop zero_lt_one hl)
    refine (Real.tendsto_exp_atTop.comp hv).congr' ?_
    filter_upwards [hu, hs] with n hn hi
    have hp : 0 < atomSize D V n :=
      mul_pos (root_pos _) (div_pos (pos_of_mul_pos_right (zero_lt_one.trans hn) (root_pos _).le)
        (adjustment_pos hi _))
    simp only [Function.comp_apply, div_mul_cancel₀ _ (Real.log_pos hn).ne', Real.exp_log hp, V]
  have hv := hh.mul h.localizes
  rw [mul_zero] at hv
  refine hv.congr' ?_
  filter_upwards [hu] with n hn
  rw [← mul_div_assoc, div_mul_cancel₀ _ (Real.log_pos hn).ne']

omit [MeasurableSpace Ω] in
theorem score_rescale (h : DominantAtom D R) (hv : DominantAtom D V)
    (hl : Tendsto (fun n => Real.log (atomSize D V n) / Real.log (atomSize D R n))
      atTop (𝓝 1)) (Y : (n : ℕ) → Fin n → Ω → Bool) (x : ℝ) :
    ∃ X : ℕ → ℝ, Tendsto X atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, eventScore D Y R n x = eventScore D Y V n (X n) := by
  refine ⟨fun n => x / (Real.log (atomSize D V n) / Real.log (atomSize D R n)), ?_, ?_⟩
  · have hh := (tendsto_const_nhds (x := x)).div hl one_ne_zero
    rw [div_one] at hh
    exact hh
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1),
    hv.grows.eventually (eventually_gt_atTop 1)] with n hr hv'
  have h₁ := Real.log_pos hr
  have h₂ := Real.log_pos hv'
  ext ω
  simp only [eventScore, scorePosition, Set.mem_ofPred_eq]
  rw [le_div_iff₀ (div_pos h₂ h₁)]
  field_simp

end Rati.SLT.DiscountProbe.Local
