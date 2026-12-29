/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointScale
import Rati.Learning.PanelTilt

/-! # Multiplying normalized changes of law

A weight for one observation can be reused on every
independent member of its panel. Suppression exponents
add, as do logarithmic moment bounds.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments Panels Real

variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] {N : I → ℕ} {f : ∀ i, A i → ℝ}
    {P : ∀ i, LawFamily W (A i)} {Q : LawFamily W (Data N A)}
    {x : W} {K : W → ℝ} {u b : I → ℝ}

def panelProduct (N : I → ℕ) (f : ∀ i, A i → ℝ) (y : Data N A) :=
  ∏ i, ∏ j, f i (y i j)

theorem panelProduct_expect (p : ∀ i, ProbDist (A i) ℝ) (f : ∀ i, A i → ℝ) (N : I → ℕ) :
    (ProbDist.pi fun i => (p i).iid (N i)).expect (panelProduct N f) =
      ∏ i, ((p i).expect (f i)) ^ (N i) := by
  unfold panelProduct
  rw [ProbDist.expect_pi_prod (fun i => (p i).iid (N i)) (fun i y => ∏ j, f i (y j))]
  exact Finset.prod_congr rfl fun i _ => by
    rw [(p i).iid_factor _ (fun _ => f i)]
    simp

theorem panelProduct_bound (p : ∀ i, ProbDist (A i) ℝ) (N : I → ℕ)
    (hn : ∀ i y, 0 ≤ f i y) (he : ∀ i, (p i).expect (f i) ≤ exp (b i)) :
    (ProbDist.pi fun i => (p i).iid (N i)).expect (panelProduct N f) ≤
      exp (∑ i, (N i : ℝ) * b i) := by
  have hh (i) : 0 ≤ (p i).expect (f i) :=
    Finset.sum_nonneg fun y _ => mul_nonneg ((p i).nonneg y) (hn i y)
  rw [panelProduct_expect, exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hh i) _)
    fun i _ => (pow_le_pow_left₀ (hh i) (he i) _).trans_eq (exp_nat_mul _ _).symm

theorem Tilt.panels (h : ∀ i, Tilt (P i) x K (u i) (exp (b i)) (f i))
    (hq : ∀ w, Q.law w = joint N (fun i => (P i).law) w) :
    Tilt Q x K (∑ i, (N i : ℝ) * u i) (exp (∑ i, (N i : ℝ) * b i))
      (panelProduct N f) := by
  refine ⟨fun y => Finset.prod_pos (fun i _ => Finset.prod_pos fun j _ => (h i).pos _),
    ?_, ?_, ?_, fun w => ?_⟩
  · rw [hq, joint, panelProduct_expect]
    exact Finset.prod_eq_one fun i _ => by rw [(h i).unit, one_pow]
  · rw [hq, joint]
    have he : (fun y => panelProduct N f y ^ 2) =
        panelProduct N (fun i y => f i y ^ 2) := by
      funext y
      simp [panelProduct, Finset.prod_pow]
    rw [he]
    exact panelProduct_bound _ _ (fun i y => sq_nonneg _) fun i => (h i).second
  · rw [hq, joint]
    have he : (fun y => (panelProduct N f y)⁻¹) =
        panelProduct N (fun i y => (f i y)⁻¹) := by
      funext y
      simp [panelProduct, Finset.prod_inv_distrib]
    rw [he]
    exact panelProduct_bound _ _ (fun i y => inv_nonneg.mpr ((h i).pos y).le)
      fun i => (h i).inverse
  rw [hq, joint, show -((∑ i, (N i : ℝ) * u i) * K w) =
    ∑ i, (N i : ℝ) * -(u i * K w) by
      simp only [Finset.sum_mul, Finset.sum_neg_distrib, mul_assoc, mul_neg]]
  exact panelProduct_bound _ _ (fun i y => ((h i).pos y).le) fun i => (h i).suppress w

end Rati.SLT.LawFamily
