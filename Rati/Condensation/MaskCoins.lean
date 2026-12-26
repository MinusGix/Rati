/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskStream

/-!
# From finite random sources to the private minimum
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

open Filter Topology
variable {E X U V D F : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype U] [Fintype V]
  (μ : Law E) (x : Bool → E → X)

theorem coalesce {α : Law U} {β : Law V} {ρ : Law D} {σ : Law F} {f : U → D} {g : V → F}
    (a : α.Push ρ f) (b : β.Push σ g) :
    (μ.prod (α.prod β)).bestExcess (masked x) ≤ (μ.prod (ρ.prod σ)).bestExcess (masked x) := by
  apply best_of_refinement (prod_push μ.push_id (prod_push a b))
  · intro i w v eq
    cases i <;> simp only [masked,Bool.false_eq_true,ite_false,ite_true,
      Prod.mk.injEq,Sum.inl.injEq,Sum.inr.injEq,Function.comp_apply] at eq ⊢
    · exact ⟨eq.1,congrArg f eq.2⟩
    exact ⟨eq.1,congrArg g eq.2⟩
  rw [info_masked,info_masked]

/-- Each reader has k independent draws, independent of the other
reader and the observations. The original encoding problem still
allows all finite extensions, messages and private slots. -/
def draws (α : Law U) (β : Law V) (k : ℕ) :=
  (μ.prod ((α.iid k).prod (β.iid k))).bestExcess (masked x)

theorem draws_antitone (α : Law U) (β : Law V) : Antitone (draws μ x α β) :=
  antitone_nat_of_succ_le fun k => coalesce μ x (α.drop_push k) (β.drop_push k)

theorem draws_limit [Nontrivial U] [Nontrivial V] (α : Law U) (β : Law V) :
    Tendsto (draws μ x α β) atTop (𝓝 (value μ x)) :=
  diffuse μ x (α := α.iid) (β := β.iid) fun _ b =>
    (α.stream_small b).and (β.stream_small b)

def fairBit : Law Bool where
  p := ProbDist.uniform
  pos i := by rw [ProbDist.uniform_apply]; positivity

theorem fairBit_rational : fairBit.Rational :=
  fun _ => ⟨1/2,by norm_num [fairBit,ProbDist.uniform_apply,one_div]⟩

/-- Restricting both masks to rational weights does not raise
the infimum. This does not imply that the infimum is attained. -/
def rationalCosts : Set ℝ :=
  {v | ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (α : Law U) (β : Law V),
    α.Rational ∧ β.Rational ∧ (μ.prod (α.prod β)).bestExcess (masked x) = v}

theorem rational_glb : IsGLB (rationalCosts μ x) (value μ x) := by
  constructor
  · rintro _ ⟨_,_,_,_,α,β,_,_,rfl⟩
    exact le_masked μ x α β
  intro v lower
  apply ge_of_tendsto (draws_limit μ x fairBit fairBit)
  exact Eventually.of_forall fun k => lower
    ⟨_,_,inferInstance,inferInstance,_,_,fairBit_rational.iid k,fairBit_rational.iid k,rfl⟩

end Rati.Condensation.TwoReader.Private
