/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFast

/-!
# Index a wrong labeling by the set of reports it changes

Rows and columns count separately, even when they share a name.
An unused name never enters the set.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}

def weight (μ : Law E) (x : Bool → E → X) (i : Bool × X) := μ.mass (x i.1) i.2

/-- Change the underlying signs on a specified subset of the alphabet. -/
def changeBits (b : E → Bool × Bool) (x : Bool → E → X) (u : Bool × X → Bool) (w : E) :=
  ((b w).1 ^^ u (false,x false w), (b w).2 ^^ u (true,x true w))

def Supported (μ : Law E) (x : Bool → E → X) (u : Bool × X → Bool) :=
  ∀ i, u i = true → 0 < weight μ x i

theorem change_exists (e : Experiment n μ x b) (c : Rule X) (k : Bool) :
    ∃ u, Supported μ x u ∧ changeBits b x u = orientBy k ∘ applyRule c x := by
  let u := fun z : Bool × X => decide (0 < weight μ x z) &&
    (labels x b z.1 z.2 ^^ decide (c z.1 z.2 = k))
  refine ⟨u,fun i yes => of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1,?_⟩
  funext w
  have h := congrFun (labels_spec e) w
  have l : labels x b false (x false w) = (b w).1 := congrArg Prod.fst h
  have r : labels x b true (x true w) = (b w).2 := congrArg Prod.snd h
  have cancel (i j : Bool) : (i ^^ (i ^^ j)) = j := by cases i <;> cases j <;> rfl
  simp only [changeBits,u,weight,μ.mass_pos,decide_true,Bool.true_and,l,r,
    cancel,Function.comp_apply,orientBy,applyRule]
  rfl

omit [Fintype E] in
theorem change_none (x : Bool → E → X) (b : E → Bool × Bool) :
    changeBits b x (fun _ => false) = b := by
  funext w
  simp [changeBits]

variable [Fintype X]

theorem change_cost (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool)
    (u : Bool × X → Bool) :
    errors μ b (changeBits b x u) = ∑ z, if u z then weight μ x z else 0 := by
  have step (i) : err μ b (changeBits b x u) i =
      ∑ y, if u (i,y) then μ.mass (x i) y else 0 := by
    have h := μ.group_on (x i) Finset.univ (fun _ => Finset.mem_univ _)
      (fun y => if u (i,y) then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    rw [h,err,ProbDist.expect]
    apply Finset.sum_congr rfl
    intro w _
    cases i
    · cases q : u (false,x false w) <;> cases h : (b w).1 <;>
        simp [changeBits,Words.read,miss,h,q]
    cases q : u (true,x true w) <;> cases h : (b w).2 <;>
      simp [changeBits,Words.read,miss,h,q]
  rw [errors,step,step,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  rfl

end Rati.Condensation.NoisyParity.Refined.Fit
