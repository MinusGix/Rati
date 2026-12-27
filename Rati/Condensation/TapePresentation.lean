/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeComponents

/-!
# Recombining information costs across the common part

Publishing the component costs its entropy. This amount plus
the mean information rate within components is exactly the
original information rate. The component adds nothing to the
private costs because the forecast already determines it.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E J Z T Q X U : Type} [Fintype E] [Fintype J] [Fintype U]
    {σ : Law J} {μ : Law E} {κ : Law U} {x : J × E → Z} {t : J × E → T}
    {q : J × E → Q} {z : J → E → U → E} {b : J → E → U → Q}

open Function

def sectionAt (x : J × E → Z) (j : J) := fun y => x (j,y)

theorem section_mass (σ : Law J) (μ : Law E) (x : J × E → Z)
    (l : FactorsThrough Prod.fst t) (j : J) (y : E) (a : Z) :
    (σ.prod μ).mass (fun w => (x w,t w)) (a,t (j,y)) =
      σ.p j * μ.mass (fun e => (x (j,e),t (j,e))) (a,t (j,y)) := by
  rw [Law.mass,Fintype.sum_prod_type,Finset.sum_eq_single j]
  · rw [Law.mass,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [prod_apply,mul_ite,mul_zero]
  · intro k _ h
    refine Finset.sum_eq_zero fun u _ => ite_eq_right fun b =>
      h (l (show t (k,u) = t (j,y) from congrArg Prod.snd b))
  simp

theorem section_posterior (σ : Law J) (μ : Law E) (x : J × E → Z)
    (l : FactorsThrough Prod.fst t) (j : J) (y : E) :
    (σ.prod μ).posterior x t (t (j,y)) =
      μ.posterior (sectionAt x j) (sectionAt t j) (t (j,y)) := by
  have e := section_mass σ μ t l j y (t (j,y))
  have m {A : Type} [Fintype A] (ρ : Law A) (w : A → T) (a : A) :
      ρ.mass (fun u => (w u,w u)) (w a,w a) = ρ.mass w (w a) :=
    pair_mass_of_factors (fun _ _ h => h) a ρ
  rw [m (σ.prod μ) t (j,y),m μ (fun u => t (j,u)) y] at e
  funext a
  rw [posterior,posterior,section_mass σ μ x l]
  have h : (σ.prod μ).mass t (t (j,y)) = σ.p j * μ.mass (sectionAt t j) (t (j,y)) := e
  rw [h,mul_div_mul_left _ _ (σ.pos _).ne']
  rfl

theorem section_H (σ : Law J) (μ : Law E) (l : FactorsThrough Prod.fst x) :
    σ.H id + σ.p.expect (fun j => μ.H (sectionAt x j)) = (σ.prod μ).H x := by
  have a := σ.prod_given_fst μ x
  have c : (σ.prod μ).H Prod.fst = σ.H id := (σ.prod_fst μ).H id
  have e : (σ.prod μ).H (fun w => (x w,w.1)) = (σ.prod μ).H x :=
    (σ.prod μ).H_congr fun _ _ => ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h (l h)⟩
  rw [← c,show σ.p.expect (fun j => μ.H (sectionAt x j)) = (σ.prod μ).given x Prod.fst from
    a.symm,given,e,add_sub_cancel]

theorem section_given (σ : Law J) (μ : Law E) (x : J × E → Z) (l : FactorsThrough Prod.fst q) :
    σ.p.expect (fun j => μ.given (sectionAt x j) (sectionAt q j)) = (σ.prod μ).given x q := by
  have a := section_H σ μ (x := fun w => (x w,q w)) (fun _ _ h => l (congrArg Prod.snd h))
  simp only [given,ProbDist.expect_sub]
  rw [← a,← section_H σ μ l,add_sub_add_left_eq_sub]
  rfl

structure Presentation (μ : Law E) (κ : Law U) (x : J × E → Z) (t : J × E → T)
    (q : J × E → Q) (z : J → E → U → E) (b : J → E → U → Q) : Prop where
  left : FactorsThrough Prod.fst x
  right : FactorsThrough Prod.fst t
  fine : FactorsThrough t q
  localLaw : ∀ j, Bridge μ (sectionAt x j) (sectionAt t j) (sectionAt q j) κ (z j) (b j)

variable (σ) (h : Presentation μ κ x t q z b)

include h

theorem Presentation.posterior (j : J) (y : E) :
    κ.mass (sectionAt x j ∘ z j y) = (σ.prod μ).posterior x t (t (j,y)) :=
  ((h.localLaw j).posterior y).trans (section_posterior σ μ x h.right j y).symm

theorem Presentation.cost :
    σ.H id + σ.p.expect (rate μ κ μ z b) = (σ.prod μ).H x - (σ.prod μ).given x q := by
  have e (j) : rate μ κ μ z b j =
      μ.H (sectionAt x j) - μ.given (sectionAt x j) (sectionAt q j) := (h.localLaw j).publicRate
  have r : FactorsThrough Prod.fst q := fun _ _ k => h.right (h.fine k)
  rw [σ.p.expect_congr e,ProbDist.expect_sub,← add_sub_assoc,section_H σ μ h.left,
    section_given σ μ x r]

theorem Presentation.read (a : Z → X) :
    σ.p.expect (privateRate μ κ z b (sectionAt (a ∘ x))) = (σ.prod μ).given (a ∘ x) q := by
  have r : FactorsThrough Prod.fst q := fun _ _ k => h.right (h.fine k)
  refine Eq.trans ?_ (section_given σ μ (a ∘ x) r)
  exact σ.p.expect_congr fun j => (h.localLaw j).privateRate a

end Rati.Condensation.Law.Marginal.Tape
