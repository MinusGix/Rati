/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityStability
import Rati.Condensation.ParitySpectrum

/-!
# The covariance of arbitrary local tests has rank one

Every covariance factors through two scalar alignments with the
individual bits. No alphabet bound or product presentation is assumed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}

/-- A test of the local report, correlated with the sign of its own bit. -/
def agreement (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool) (i : Bool) (f : X → ℝ) :=
  μ.p.expect (fun w => f (x i w) * NoisyParity.sign (Words.read i (b w)))

theorem cell_sign (n : Noise) (a c : Bool) :
    4 * cell n a c = 1 + (1 - 2 * n.p) * NoisyParity.sign a * NoisyParity.sign c := by
  cases a <;> cases c <;> norm_num [cell,NoisyParity.sign] <;> ring

theorem rank_one (e : Experiment n μ x b) (f g : X → ℝ) :
    μ.p.expect (fun w => f (x false w) * g (x true w)) -
      μ.p.expect (f ∘ x false) * μ.p.expect (g ∘ x true) =
      (1 - 2 * n.p) * agreement μ x b false f * agreement μ x b true g := by
  classical
  let l := Finset.univ.image (x false)
  let r := Finset.univ.image (x true)
  let bit (i : Bool) := Function.extend (x i) (Words.read i ∘ b) (fun _ => false)
  have hit (i w) : bit i (x i w) = Words.read i (b w) := congrFun ((e.reads i).extend_comp _) w
  have term (i h) : agreement μ x b i h =
      ∑ a ∈ Finset.univ.image (x i), μ.mass (x i) a * (h a * NoisyParity.sign (bit i a)) := by
    rw [μ.group (x i) (fun a => h a * NoisyParity.sign (bit i a))]
    simp only [agreement,ProbDist.expect,hit]
  have pair := μ.group_on (reports x) (l ×ˢ r)
    (fun w => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ w),
      Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩) (fun z => f z.1 * g z.2)
  rw [sub_eq_iff_eq_add,term,term]
  simp only [ProbDist.expect,Function.comp_apply,← μ.group (x false) f,← μ.group (x true) g]
  change (∑ w, μ.p w * (f (reports x w).1 * g (reports x w).2)) = _
  rw [← pair,Finset.sum_product]
  simp only [mul_assoc,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
  rw [e.density,hit,hit,cell_sign]
  simp only [Words.read,Bool.false_eq_true,ite_false,ite_true]
  ring

end Rati.Condensation.NoisyParity.Refined.Fit
