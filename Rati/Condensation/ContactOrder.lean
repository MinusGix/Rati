/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PolarPowers
import Rati.Condensation.PointIdeal

/-!
# From ideal powers to orders of orthogonality

Track all centered multiples in the induction. Multiplying by
a generator of the point ideal increases the order by one,
while an arbitrary polynomial multiplier preserves it.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function Rati.Learning

open BitPoly MvPolynomial Filter
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ} {P Q : MvPolynomial E ℝ}

/-- Sufficiently large block sizes work for every choice of
disjoint blocks. The size may depend on the extra powers k. -/
def Vanishes (σ : Law E) (r : ℕ) (P : MvPolynomial E ℝ) :=
  ∀ k : E → ℕ, ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (b : E → Fin (width m) → Fin n),
    Separate σ univ b → OrthogonalBelow σ (r + ∑ i, k i)
      (fun w => evaluate b w (P * centeredPower σ.p k))

theorem Vanishes.zero : Vanishes σ r 0 := by
  refine fun k => Eventually.of_forall fun _ _ _ _ => ?_
  simp only [zero_mul,map_zero]
  exact .zero

theorem Vanishes.add (a : Vanishes σ r P) (b : Vanishes σ r Q) : Vanishes σ r (P+Q) := by
  intro k
  filter_upwards [a k,b k] with _ h t
  intro n d e A l v u
  have x := h n d e l v u
  have y := t n d e l v u
  simp only [add_mul,map_add,ProbDist.expect_add,x,y,add_zero]

theorem Vanishes.scale (a : Vanishes σ r P) (x : ℝ) : Vanishes σ r (C x * P) := by
  intro k
  filter_upwards [a k] with _ h
  intro n b e
  simp only [mul_assoc,evaluate_scale]
  exact (h n b e).scale x

theorem Vanishes.shift (a : Vanishes σ r P) (j : E) :
    Vanishes σ (r+1) (P * (X j - C (σ.p j))) := by
  classical
  intro k
  let g (i : E) := k i + if i = j then 1 else 0
  have d : centeredPower σ.p g = (X j - C (σ.p j)) * centeredPower σ.p k := by
    simp only [centeredPower,g,pow_add,prod_mul_distrib]
    rw [mul_comm]
    refine congrArg (· * _) ?_
    rw [prod_eq_single j]
    · simp
    · intro i _ h
      simp [h]
    simp
  have e : r + ∑ i, g i = r + 1 + ∑ i, k i := by
    simp [g,sum_add_distrib,add_comm,add_left_comm]
  simpa only [d,e,mul_assoc] using a g

theorem vanishes_base [Nontrivial E] (σ : Law E) (P : MvPolynomial E ℝ) : Vanishes σ 0 P := by
  induction P using MvPolynomial.induction_on with
  | C x =>
    intro k
    filter_upwards [eventually_all.mpr (fun i => eventually_ge_atTop (k i))] with m h
    intro n b e
    simp only [zero_add,evaluate_scale]
    exact (centered_below e k h).scale x
  | add _ _ a b => exact a.add b
  | mul_X P j a =>
    have v : Vanishes σ 0 (P * (X j - C (σ.p j))) := by
      intro k
      filter_upwards [a.shift j k] with _ h
      exact fun n b e => (h n b e).mono (by omega)
    rw [show P * X j = P * (X j - C (σ.p j)) + C (σ.p j) * P by ring]
    exact v.add (a.scale _)

theorem vanishes_of_mem [Nontrivial E] (a : P ∈ atPoint σ.p.prob ^ r) :
    Vanishes σ r P := by
  induction r generalizing P with
  | zero => exact vanishes_base σ _
  | succ r ih =>
    rw [pow_succ] at a
    refine Submodule.mul_induction_on a ?_ (fun _ _ h t => h.add t)
    intro Q b F c
    induction c using Submodule.span_induction generalizing Q with
    | mem x u =>
      obtain ⟨i,rfl⟩ := u
      exact (ih b).shift i
    | zero =>
      rw [mul_zero]
      exact Vanishes.zero
    | add x y _ _ l v =>
      rw [mul_add]
      exact (l Q b).add (v Q b)
    | smul y x _ l =>
      rw [smul_eq_mul,← mul_assoc]
      exact l _ (Ideal.mul_mem_right y _ b)

theorem vanish_score [Nontrivial E] (a : P ∈ atPoint σ.p.prob ^ r) :
    ∃ (m n : ℕ) (b : E → Fin (width m) → Fin n),
      OrthogonalBelow σ r (fun w => evaluate b w P) := by
  obtain ⟨m,c⟩ := (vanishes_of_mem a (fun _ => 0)).exists
  obtain ⟨n,b,d⟩ := blocks σ (width m) univ
  exact ⟨m,n,b,by simpa [centeredPower] using c n b d⟩

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
