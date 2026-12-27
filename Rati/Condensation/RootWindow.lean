/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactRoot
import Rati.Condensation.InformationRoot

/-!
# Exact finite prices near the full information of an optimum

At any fixed target the minimum one-draw price is a lower bound at
every length. A single constant suffices in the square-root upper
bound. For minimizing targets on imperfect sources this order is
sharp from three positions onward, uniformly over private masks.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

section

variable [Nonempty D]

theorem ExactCode.minimum (a : ExactCode μ x K n r v) (l : 1 ≤ r) (k : r ≤ n) :
    minimumPrice μ x K 0 ≤ v := by
  let _ : NeZero n := ⟨by omega⟩
  exact (least_price μ x K le_rfl).2 (a.sampled l).region

theorem ExactCodeOn.minimum {h : ν.Push (μ.iid n) z} (a : ExactCodeOn h y K r v)
    (l : 1 ≤ r) (k : r ≤ n) (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (g : info ν y ≤ info (μ.iid n) (words n x)) (t : stateGain (words n x) h y = 0) :
    minimumPrice μ x K 0 ≤ v := by
  let _ : NeZero n := ⟨by omega⟩
  exact (least_price μ x K le_rfl).2 ((a.sampled l).region f g t)

theorem finite_window (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {n r : ℕ}, 1 ≤ r → r ≤ n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        (h : ν.Push (μ.iid n) z) {y : Bool → F → Y},
        (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
        info ν y ≤ info (μ.iid n) (words n x) → stateGain (words n x) h y = 0 →
        ExactCodeOn h y K r (minimumPrice μ x K 0 + A * √((r:ℝ) / n)) ∧
        ∀ {v : ℝ}, ExactCodeOn h y K r v → minimumPrice μ x K 0 ≤ v := by
  obtain ⟨A,p,b⟩ := price_root μ x K
  exact ⟨A,p,fun {_ _} l k {_ _} _ {_ _} h {_} f g t =>
    ⟨(b l k).refine h f g,fun {_} u => u.minimum l k f g t⟩⟩

end

/-- The target may vary with both the order and the length. -/
theorem root_near (no : ¬ HasPerfect x μ) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ {n r : ℕ}, 3 ≤ r → r ≤ n →
      ∀ {D : Type} [Fintype D] {K : Channel E D ℝ} {v : ℝ},
        Dominated μ x K (singleRate μ x) →
        singleRate μ x + info μ x - mutualInfo μ.p K ≤ d * √((r:ℝ) / n) →
        ExactCode μ x K n r v → singleRate μ x + c * √((r:ℝ) / n) ≤ v := by
  obtain ⟨c,δ,u,p,g⟩ := root_deficit no
  have t := singleRate_pos μ x no
  have w := add_pos_of_pos_of_nonneg t (nonneg_info μ x)
  let d := min (c/2) (δ/2)
  have q : 0 < d := lt_min (half_pos u) (half_pos p)
  refine ⟨singleRate μ x * d / (singleRate μ x + info μ x),d,div_pos (mul_pos t q) w,q,?_⟩
  intro n r l k D _ K v a b e
  have y := (fraction_scale (show 1 ≤ r by omega) k).1
  have j := sqrt_nonneg ((r:ℝ)/n)
  have o : directPrice μ x K < singleRate μ x + δ := by
    have m := mul_le_of_le_one_right q.le (sqrt_le_one.mpr y.2)
    linarith only [a.loss,b,m,show d ≤ δ/2 from min_le_right _ _,p]
  have z' := g l k o e
  have k' := mul_le_mul_of_nonneg_right (show d ≤ c/2 from min_le_left _ _) j
  rw [← le_sub_iff_add_le',div_mul_eq_mul_div,mul_assoc]
  exact (div_le_iff₀ w).mpr ((mul_le_mul_of_nonneg_left (by linarith only [b,k']) t.le).trans z')

theorem optimal_root (no : ¬ HasPerfect x μ) (o : directPrice μ x K = singleRate μ x) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {n r : ℕ}, 3 ≤ r → r ≤ n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        (h : ν.Push (μ.iid n) z) {y : Bool → F → Y},
        (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
        info ν y ≤ info (μ.iid n) (words n x) →
        ExactCodeOn h y K r (singleRate μ x + A * √((r:ℝ) / n)) ∧
        ∀ {v : ℝ}, ExactCodeOn h y K r v → singleRate μ x + c * √((r:ℝ) / n) ≤ v := by
  have : Nonempty D := by
    obtain ⟨_,_,ρ,_,t,_,_⟩ := μ.realize_channel K
    exact ρ.nonempty.map t
  obtain ⟨c,p,b⟩ := root_gap_on no
  obtain ⟨A,u,l⟩ := ((direct_exact μ x K).mono o.le).root
  exact ⟨c,A,p,u,fun {_ _} d k {_ _} _ {_ _} h {_} f g =>
    ⟨(l (by omega) k).refine h f g,fun {_} a => b d k f g o a⟩⟩

end Rati.Condensation.TwoReader.Experiment
