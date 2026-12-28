/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! # Testing an ordered family of likelihood ratios

On a finite sample space a union of upper threshold events is attained
by one of them. Markov's inequality for a single ratio then controls
the whole union, regardless of the size of the parameter space.
-/

namespace Rati.Learning
open MeasureTheory Set

variable {Ω X W : Type*} [MeasurableSpace Ω] [Finite X] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : Ω → X} {L : X → W → ℝ} {S : Set W} {R : ℝ}

theorem ordered_test (hR : 0 < R) (z : X → ℝ)
    (hL : ∀ w ∈ S, ∀ x, 0 ≤ L x w)
    (hE : ∀ w ∈ S, Integrable (fun ω => L (Y ω) w) P ∧ (∫ ω, L (Y ω) w ∂P) ≤ 1)
    (hz : ∀ w ∈ S, ∀ x y, z x ≤ z y → L x w ≤ L y w) :
    P.real {ω | ∃ w ∈ S, R < L (Y ω) w} ≤ 1 / R := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let A := Finset.univ.filter (fun x => ∃ w ∈ S, R < L x w)
  by_cases ha : A.Nonempty
  · obtain ⟨x, hx, hmin⟩ := A.exists_min_image z ha
    obtain ⟨w, hw, h⟩ := (Finset.mem_filter.mp hx).2
    have ht := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω => hL w hw (Y ω)) (hE w hw).1 R
    rw [le_div_iff₀ hR, mul_comm]
    refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hR.le).trans
      (ht.trans (hE w hw).2)
    exact fun ω hω => h.le.trans (hz w hw _ _ (hmin (Y ω)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩)))
  · have he : {ω | ∃ w ∈ S, R < L (Y ω) w} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω => ha ⟨Y ω,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩⟩
    rw [he, measureReal_empty]
    positivity

/-- Either tail may be relevant. The factor two pays for both signs. -/
theorem two_sided_test (hR : 0 < R) (z : X → ℝ)
    (hL : ∀ w ∈ S, ∀ x, 0 ≤ L x w)
    (hE : ∀ w ∈ S, Integrable (fun ω => L (Y ω) w) P ∧ (∫ ω, L (Y ω) w ∂P) ≤ 1)
    (hz : ∀ w ∈ S, (∀ x y, z x ≤ z y → L x w ≤ L y w) ∨
      (∀ x y, z y ≤ z x → L x w ≤ L y w)) :
    P.real {ω | ∃ w ∈ S, R < L (Y ω) w} ≤ 2 / R := by
  let A := {w ∈ S | ∀ x y, z x ≤ z y → L x w ≤ L y w}
  let B := {w ∈ S | ∀ x y, z y ≤ z x → L x w ≤ L y w}
  have h₁ := ordered_test (S := A) hR z (fun w hw => hL w hw.1)
    (fun w hw => hE w hw.1) (fun _ hw => hw.2)
  have h₂ := ordered_test (S := B) hR (fun x => -z x) (fun w hw => hL w hw.1)
    (fun w hw => hE w hw.1) (fun _ hw x y h => hw.2 x y (neg_le_neg_iff.mp h))
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ h₂).trans_eq (by ring)))
  rintro ω ⟨w, hw, h⟩
  exact (hz w hw).elim (fun ha => Or.inl ⟨w, ⟨hw, ha⟩, h⟩) fun hb =>
    Or.inr ⟨w, ⟨hw, hb⟩, h⟩

end Rati.Learning
