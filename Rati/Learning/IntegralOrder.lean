/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Likelihood ratio order under integration

This two-by-two integral determinant identity needs only integrability
of the four pairings. It gives the order of integrated reports from
the order of their densities. Neither ratio has to exist at every
point. The proof uses iterated integrals on an arbitrary measure space.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g u v : Ω → ℝ}

def pairDet (f g : Ω → ℝ) (x y : Ω) := f x * g y - g x * f y

structure IntegrablePairs (P : Measure Ω) (f g u v : Ω → ℝ) : Prop where
  fu : Integrable (fun x => f x * u x) P
  fv : Integrable (fun x => f x * v x) P
  gu : Integrable (fun x => g x * u x) P
  gv : Integrable (fun x => g x * v x) P

namespace IntegrablePairs

variable (h : IntegrablePairs P f g u v)
include h

theorem row (x : Ω) :
    Integrable (fun y => pairDet f g x y * pairDet u v x y) P ∧
    (∫ y, pairDet f g x y * pairDet u v x y ∂P) =
      f x * u x * (∫ y, g y * v y ∂P) + g x * v x * (∫ y, f y * u y ∂P) -
      (g x * u x * (∫ y, f y * v y ∂P) + f x * v x * (∫ y, g y * u y ∂P)) := by
  have he (y) : pairDet f g x y * pairDet u v x y =
      f x * u x * (g y * v y) + g x * v x * (f y * u y) -
      (g x * u x * (f y * v y) + f x * v x * (g y * u y)) := by
    unfold pairDet
    ring
  simp_rw [he]
  have ha : Integrable (fun y => f x * u x * (g y * v y) + g x * v x * (f y * u y)) P :=
    (h.gv.const_mul _).add (h.fu.const_mul _)
  have hb : Integrable (fun y => g x * u x * (f y * v y) + f x * v x * (g y * u y)) P :=
    (h.fv.const_mul _).add (h.gu.const_mul _)
  refine ⟨ha.sub hb, ?_⟩
  rw [integral_sub ha hb, integral_add (h.gv.const_mul _) (h.fu.const_mul _),
    integral_add (h.fv.const_mul _) (h.gu.const_mul _)]
  simp only [integral_const_mul]

theorem determinant :
    Integrable (fun x => ∫ y, pairDet f g x y * pairDet u v x y ∂P) P ∧
    (∫ x, ∫ y, pairDet f g x y * pairDet u v x y ∂P ∂P) = 2 *
      ((∫ x, g x * v x ∂P) * (∫ x, f x * u x ∂P) -
      (∫ x, g x * u x ∂P) * (∫ x, f x * v x ∂P)) := by
  simp_rw [fun x => (h.row x).2]
  have ha : Integrable (fun x => f x * u x * (∫ y, g y * v y ∂P) +
      g x * v x * (∫ y, f y * u y ∂P)) P := (h.fu.mul_const _).add (h.gv.mul_const _)
  have hb : Integrable (fun x => g x * u x * (∫ y, f y * v y ∂P) +
      f x * v x * (∫ y, g y * u y ∂P)) P := (h.gu.mul_const _).add (h.fv.mul_const _)
  refine ⟨ha.sub hb, ?_⟩
  rw [integral_sub ha hb, integral_add (h.fu.mul_const _) (h.gv.mul_const _),
    integral_add (h.gu.mul_const _) (h.fv.mul_const _),
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
  ring

theorem le (he : ∀ᵐ x ∂P, ∀ᵐ y ∂P, 0 ≤ pairDet f g x y * pairDet u v x y) :
    (∫ x, g x * u x ∂P) * (∫ x, f x * v x ∂P) ≤
      (∫ x, g x * v x ∂P) * (∫ x, f x * u x ∂P) := by
  have hh := (integral_nonneg_of_ae (he.mono fun _ hx =>
    integral_nonneg_of_ae hx)).trans_eq h.determinant.2
  linarith only [hh]

theorem eq_iff (he : ∀ᵐ x ∂P, ∀ᵐ y ∂P, 0 ≤ pairDet f g x y * pairDet u v x y) :
    (∫ x, g x * u x ∂P) * (∫ x, f x * v x ∂P) =
      (∫ x, g x * v x ∂P) * (∫ x, f x * u x ∂P) ↔
      ∀ᵐ x ∂P, ∀ᵐ y ∂P, pairDet f g x y * pairDet u v x y = 0 := by
  let T := fun x => ∫ y, pairDet f g x y * pairDet u v x y ∂P
  have hT : 0 ≤ᵐ[P] T := he.mono fun _ hx => integral_nonneg_of_ae hx
  have hh : (∫ x, T x ∂P) = 0 ↔
      (∫ x, g x * u x ∂P) * (∫ x, f x * v x ∂P) =
      (∫ x, g x * v x ∂P) * (∫ x, f x * u x ∂P) := by
    unfold T
    rw [h.determinant.2, mul_eq_zero, or_iff_right (two_ne_zero : (2 : ℝ) ≠ 0),
      sub_eq_zero, eq_comm]
  rw [← hh, integral_eq_zero_iff_of_nonneg_ae hT h.determinant.1]
  constructor
  · intro hv
    filter_upwards [he, hv] with x hx hi
    exact (integral_eq_zero_iff_of_nonneg_ae hx (h.row x).1).mp hi
  intro hv
  filter_upwards [he, hv] with x hx hi
  exact (integral_eq_zero_iff_of_nonneg_ae hx (h.row x).1).mpr hi

theorem lt [NeZero P] (he : ∀ᵐ x ∂P, ∀ᵐ y ∂P, 0 < pairDet f g x y * pairDet u v x y) :
    (∫ x, g x * u x ∂P) * (∫ x, f x * v x ∂P) <
      (∫ x, g x * v x ∂P) * (∫ x, f x * u x ∂P) := by
  have hn := he.mono fun _ hx => hx.mono fun _ hy => hy.le
  refine lt_of_le_of_ne (h.le hn) fun hh => ?_
  obtain ⟨x, h₁, h₂⟩ := (he.and ((h.eq_iff hn).mp hh)).exists
  obtain ⟨y, hp, hz⟩ := (h₁.and h₂).exists
  exact hp.ne' hz

end IntegrablePairs
end Rati.Learning
