/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordVolume
import Rati.Condensation.SharedTags

/-!
# Restrictions on simultaneous copying from a single likely word

A product law on input and tag letters determines the volume. Apply
the pointwise bound at a constant input, regardless of its tags.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Finset Marginal Marginal.WordKernel
variable {J D : Type} [Fintype J] [Fintype D] {σ : Law J} {κ : Law D} {τ : Law Bool}
    {n t r : ℕ} {b : ℝ}

/-- A weighted binomial sum at any chosen input letter.
Only an upper bound on the probability of each tag is needed. -/
theorem Supplies.volume (v : Supplies σ κ n r) (l : 2 * t ≤ r) (a : J)
    (p : 0 ≤ b) (h : ∀ d, (1 + b) * (σ.p a * κ.p d) ≤ 1) :
    σ.p a ^ n * (∑ k ∈ Finset.range (t+1), (n.choose k : ℝ) * b^k) ≤ 1 := by
  obtain ⟨f,u⟩ := v
  let x := fun _ : Fin n => a
  let y := fun i => (a,f x i)
  have q : (σ.iid n).p x * WordKernel.volume (σ.prod κ) y t ≤ 1 := u.input_bound l x
  rw [iid_apply] at q
  simp only [x,prod_const,card_univ,Fintype.card_fin] at q
  refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (σ.p.nonneg a) _)).trans q
  have e : ∑ k ∈ Finset.range (t+1), (n.choose k : ℝ) * b^k =
      ∑ s ∈ SignedFilter.small n t, b^s.card := by
    rw [layers n t (fun i => b^i)]
    simp only [nsmul_eq_mul]
  rw [e]
  refine sum_le_sum fun s _ => ?_
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => p) (fun i _ => ?_)
  rw [weight,le_sub_iff_add_le,add_comm,← one_div,le_div_iff₀ ((σ.prod κ).pos _)]
  exact h _

theorem Supplies.support (v : Supplies σ κ n r) (l : 2 * t ≤ r) :
    ∑ k ∈ Finset.range (t+1), n.choose k * (Fintype.card J * Fintype.card D - 1)^k ≤
      Fintype.card J ^ n := by
  obtain ⟨_,h⟩ := v
  have u := h.count_bound l
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,WordKernel.count,
    layers n t (fun k => (Fintype.card J * Fintype.card D - 1)^k)] at u
  simpa only [smul_eq_mul] using u

theorem square_peak (e : τ.p true ^ 2 = 1 / 2) (d : Bool) :
    (1 + 1) * (τ.p true * τ.p d) ≤ 1 := by
  have y : 1 / 2 ≤ τ.p true := by
    linarith only [e,mul_le_of_le_one_right (τ.p.nonneg true) (τ.p.le_one true)]
  have q (x : Bool) : τ.p x ≤ τ.p true := by
    have s := τ.p.sum_eq_one
    rw [Fintype.sum_bool] at s
    cases x <;> linarith only [s,y]
  linarith only [e,mul_le_mul_of_nonneg_left (q d) (τ.p.nonneg true)]

/-- Under the square-root bias, each joint letter has probability at
most a half, and the all-true input alone has mass 2^(-n/2). -/
theorem square_volume (e : τ.p true ^ 2 = 1 / 2)
    (v : ExactCode τ (fun _ => id) (withTag τ id τ) n r 0) (l : 2 * t ≤ r) :
    (∑ k ∈ Finset.range (t+1), n.choose k) ^ 2 ≤ 2 ^ n := by
  have a := (tag_iff.mp v).volume l true zero_le_one (square_peak e)
  simp only [one_pow,mul_one] at a
  have b := pow_le_pow_left₀ (mul_nonneg (pow_nonneg (τ.p.nonneg true) _)
    (sum_nonneg (fun _ _ => Nat.cast_nonneg _))) a 2
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,e,one_div,inv_pow,one_pow,
    inv_mul_le_iff₀ (by positivity),mul_one] at b
  exact_mod_cast b

theorem square_pair_length (e : τ.p true ^ 2 = 1 / 2)
    (v : ExactCode τ (fun _ => id) (withTag τ id τ) n r 0) (p : 0 < n) (l : 2 ≤ r) :
    6 ≤ n := by
  have a := square_volume e v (t := 1) l
  by_contra! h
  interval_cases n <;> norm_num [Finset.sum_range_succ] at a

end Rati.Condensation.TwoReader.Experiment
