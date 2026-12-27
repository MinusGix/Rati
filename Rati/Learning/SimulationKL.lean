/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Minimax
import Rati.Learning.RowErrors
import Rati.Learning.BayesComparison

/-!
# Comparison from a mean relative entropy bound

The same simulator works across changes of prior. The change
of weights enters through its second moment.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

open Real

variable {X Y Z A : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
    (K : Channel X Y ℝ) (L : Channel X Z ℝ)

/-- Bound the divergence of the target from its simulation.
The support condition is explicit even on rows of prior mass zero. -/
def SimulatesKL (p : ProbDist X ℝ) (b : ℝ) :=
  ∃ G : Channel Y Z ℝ, (∀ x, AbsCont (L x) (G.comp K x)) ∧
    (∑ x, p x * klDiv (L x) (G.comp K x)) ≤ b

variable {K L} {p : ProbDist X ℝ} {b ε : ℝ}

theorem SimulatesKL.mono (h : K.SimulatesKL L p b) (e : b ≤ ε) :
    K.SimulatesKL L p ε := by
  obtain ⟨G,a,t⟩ := h
  exact ⟨G,a,t.trans e⟩

theorem SimulatesKL.control (h : K.SimulatesKL L p b) :
    ∃ G : Channel Y Z ℝ,
      (∀ x, 2 * p x * tvDist (L x) (G.comp K x) ^ 2 ≤ b) ∧
      ∀ r : X → ℝ, K.meanError L G (fun x => p x * r x) ^ 2 ≤
        p.expect (fun x => r x ^ 2) * (b / 2) := by
  obtain ⟨G,c,k⟩ := h
  let d := fun x => tvDist (L x) (G.comp K x)
  have m (x) : d x ^ 2 ≤ klDiv (L x) (G.comp K x) / 2 := by
    have u := tvDist_le_sqrt_klDiv _ _ (c x)
    exact ((sq_le_sq₀ (tvDist_nonneg _ _) (sqrt_nonneg _)).mpr u).trans_eq
      (sq_sqrt (div_nonneg (klDiv_nonneg (c x)) zero_le_two))
  have s : p.expect (fun x => d x ^ 2) ≤ b / 2 := by
    refine (p.expect_mono m).trans ?_
    simp only [ProbDist.expect,← mul_div_assoc,← Finset.sum_div]
    exact div_le_div_of_nonneg_right k zero_le_two
  refine ⟨G,?_,?_⟩
  · intro x
    have e : p x * d x ^ 2 ≤ b / 2 :=
      (Finset.single_le_sum (f := fun y => p y * d y ^ 2)
        (fun y _ => mul_nonneg (p.nonneg _) (sq_nonneg _)) (Finset.mem_univ x)).trans s
    change 2 * p x * d x ^ 2 ≤ b
    linarith only [e]
  intro r
  have a := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => √(p x) * r x) (fun x => √(p x) * d x)
  have l (x) : √(p x) * r x * (√(p x) * d x) = p x * r x * d x := by
    rw [mul_mul_mul_comm,← sq,sq_sqrt (p.nonneg _),mul_assoc]
  simp_rw [l,mul_pow,sq_sqrt (p.nonneg _)] at a
  exact a.trans (mul_le_mul_of_nonneg_left s
    (Finset.sum_nonneg fun _ _ => mul_nonneg (p.nonneg _) (sq_nonneg _)))

theorem SimulatesKL.uniform (h : K.SimulatesKL L p b) (a : ∀ x, 0 < p x)
    (e : 0 ≤ ε) (s : ∀ x, b ≤ 2 * p x * ε ^ 2) : K.Simulates L ε := by
  obtain ⟨G,g,_⟩ := h.control
  exact ⟨G,fun x => (sq_le_sq₀ (tvDist_nonneg _ _) e).mp
    (le_of_mul_le_mul_left ((g x).trans (s x)) (mul_pos two_pos (a x)))⟩

theorem SimulatesKL.bayes_change [Nonempty A] (h : K.SimulatesKL L p b)
    (w : ProbDist X ℝ) (r : X → ℝ) (a : ∀ x, w x = p x * r x)
    {u : X → A → ℝ} (t : UnitPayoff u) :
    L.bayesValue w u ≤ K.bayesValue w u + √(p.expect (fun x => r x ^ 2) * (b / 2)) := by
  obtain ⟨G,_,g⟩ := h.control
  have z : K.SimulatesRows L (fun x => tvDist (L x) (G.comp K x)) := ⟨G,fun _ => le_rfl⟩
  have c (x : X) (i : A) : weighted w u x i ∈ Icc 0 (p x * r x) := by
    rw [← a]
    exact ⟨mul_nonneg (w.nonneg _) (t _ _).1,mul_le_of_le_one_right (w.nonneg _) (t _ _).2⟩
  exact (z.optimum_le c).trans (add_le_add le_rfl (le_sqrt_of_sq_le (g r)))

theorem SimulatesKL.bayes [Nonempty A] (h : K.SimulatesKL L p b)
    {u : X → A → ℝ} (t : UnitPayoff u) :
    L.bayesValue p u ≤ K.bayesValue p u + √(b / 2) := by
  simpa only [one_pow,ProbDist.expect_const,one_mul] using
    h.bayes_change p (fun _ => 1) (fun _ => (mul_one _).symm) t

end Rati.Learning.Channel
