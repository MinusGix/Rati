/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HistorySupplement
import Rati.Condensation.MomentSupplement

/-!
# A price for dependence hidden from single positions

Suppose a message leaves each inspected tuple conditionally
independent. If revealing the past still moves the probability
of some state by a fixed amount on average, the total price
above the limiting line is at least of order r log(en/r).
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local
variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law E} {ν : Law F}
    {n : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {C τ ε : ℝ}

open Marginal

theorem shift_cost (μ : Law E) (x : Bool → E → X) (p : 0 < singleRate μ x)
    {δ : ℝ} (d : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {F S : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        (h : ν.Push (μ.iid n) z) (s : F → S),
      Independent ν z s r → ∀ {v : ℝ}, price (words n x) h s ≤ n * v →
        ∀ a : E, n * δ ≤ shift ν z s a →
          singleRate μ x + c * modulus (r / (n : ℝ)) ≤ v := by
  let ε := min (δ/5) 1
  have e : ε ∈ Ioc (0 : ℝ) 1 := ⟨by unfold ε; positivity,min_le_right _ _⟩
  have w : 5*ε ≤ δ := by linarith only [show ε ≤ δ/5 from min_le_left _ _]
  obtain ⟨B,b,g⟩ := supplement μ x p e.1
  let C := 4 + tiltFee ε / ε^2
  have o : 0 < C := by have := tiltFee_pos e; unfold C; positivity
  refine ⟨ε / (C * B),div_pos e.1 (mul_pos o b),
    fun {n r} l k {F S} _ {ν z} h s j {v} q a m => ?_⟩
  have nn : 0 < n := by omega
  let _ : NeZero n := ⟨nn.ne'⟩
  obtain ⟨T,_,t,i,u⟩ := g h s a q
  have y : 0 < (n:ℝ) := Nat.cast_pos.mpr nn
  have x1 : n * (2 * ε) ≤ ν.p.expect (fun w => ∑ i, movement ν z s t w i) := by
    linarith only [m,u,mul_le_mul_of_nonneg_left w y.le]
  have high := (j.move_cost t l k e x1).trans (mul_le_mul_of_nonneg_left i o.le)
  rw [← le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ (mul_pos o b)]
  apply le_of_mul_le_mul_left _ y
  linarith only [high]

/-- A form uniform over the public alphabet, observations and length. -/
theorem small_shift (μ : Law E) (x : Bool → E → X) (p : 0 < singleRate μ x)
    {δ : ℝ} (d : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      ∀ {F S : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
        (h : ν.Push (μ.iid n) z) (s : F → S),
      Independent ν z s r → ∀ {v : ℝ}, price (words n x) h s ≤ n * v →
        v < singleRate μ x + c * modulus (r / (n : ℝ)) →
          (∑ a, shift ν z s a) ≤ n * δ := by
  have t : Nonempty E := μ.nonempty
  have ne : 0 < (Fintype.card E : ℝ) := by positivity
  obtain ⟨c,o,g⟩ := shift_cost μ x p (div_pos d ne)
  refine ⟨c,o,fun {_ _} l k {_ _} _ {_ _} h s j {_} q y => ?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    (lt_of_not_ge fun b => y.not_ge (g l k h s j q a b)).le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

end Rati.Condensation.TwoReader.Experiment
