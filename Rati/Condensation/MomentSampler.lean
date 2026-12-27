/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentRounding
import Rati.Condensation.UniformSampler

/-!
# Exact sampling near the moments of a biased word

Subtract the moments of the rounded list and apply the signed inverse
to the residual. The reserve covers the negative part on every word.
The empty-set test enforces total mass one.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
namespace BitMoments

variable {n r b t : ℕ} {σ : Law Bool}
    {z : ℕ → ℝ} {D : Type} [Fintype D] {α : Law D}

def adjust (u : Small n r → ℝ) (s : Small n r) :=
  ∑ a, u a * coeff a.val s.val

theorem adjust_identity (u : Small n r → ℝ) (j : Small n r) :
    ∑ s, adjust u s * allOn j.val (bits s.val) = u j := by
  simp only [adjust,sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← mul_sum,inverse]
  simp [mul_ite]

theorem adjust_grid {u : Small n r → ℝ} (g : ∀ a, OnGrid b (u a)) (s : Small n r) :
    OnGrid b (adjust u s) := by
  exact OnGrid.sum fun a _ => (g a).mul (coeff_grid _ _)

theorem Budget.adjust_bound (k : Budget σ n r t) {u : Small n r → ℝ}
    (h : ∀ a, |u a| ≤ 1 / 2 ^ (6 * t) + (2 ^ t + 1) * (1 / 2 ^ (6 * t))) (s : Small n r) :
    0 ≤ reserve t + adjust u s := by
  suffices |adjust u s| ≤ reserve t from by linarith only [(abs_le.mp this).1]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum
    (g := fun _ => (1:ℝ) / 2^(6*t) + (2^t+1) * (1/2^(6*t))) (fun a _ => ?_)) ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (coeff_bound _ _)).trans (h a)
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right k.count (by positivity)).trans (correction_fits k.pos)

private theorem grid_test {x : ℝ} (u : OnGrid b x) (a : Finset (Fin n)) (w : Fin n → Bool) :
    OnGrid b (x * allOn a w) := by
  rcases allOn_cases a w with h|h <;> rw [h]
  · rw [mul_zero]; exact .zero
  rw [mul_one]; exact u

theorem Budget.sample (k : Budget σ n r t) (h : 6 * t ≤ b)
    (p : α.IsUniform) (c : Fintype.card D = 2 ^ b)
    (e : z 0 = 1) (g : ∀ i ≤ r, OnGrid b (z i))
    (v : ∀ i ≤ r, |z i - σ.p true ^ i| ≤ 1 / 2 ^ (6 * t)) :
    ∃ f : D → Fin n → Bool, ∀ a : Finset (Fin n), a.card ≤ r →
      α.p.expect (fun w => allOn a (f w)) = z a.card := by
  obtain ⟨d,m,l,y⟩ := k.round h
  let u (a : Small n r) := z a.val.card -
    ((∑ s : Small n r, reserve t * allOn a.val (bits s.val)) +
    ∑ i, m i * allOn a.val (d.get i))
  have grid (a : Small n r) : OnGrid b (u a) :=
    (g _ (size a)).sub ((OnGrid.sum fun _ _ => grid_test (reserve_grid h) _ _).add
      (OnGrid.sum fun i _ => grid_test (l i).1 _ _))
  have nonneg (s : Small n r) : 0 ≤ reserve t + adjust u s :=
    k.adjust_bound (fun a => (abs_sub_le _ _ _).trans (add_le_add (v _ (size a)) (y a))) s
  let w : Small n r ⊕ d.Ω → ℝ := Sum.elim (fun s => reserve t + adjust u s) m
  let out : Small n r ⊕ d.Ω → Fin n → Bool := Sum.elim (fun s => bits s.val) d.get
  have hit (a : Finset (Fin n)) (b : a.card ≤ r) :
      ∑ i, w i * allOn a (out i) = z a.card := by
    let j : Small n r := ⟨a,mem_filter.mpr ⟨mem_univ _,b⟩⟩
    simp only [Fintype.sum_sum_type,w,out,Sum.elim_inl,Sum.elim_inr,add_mul,sum_add_distrib]
    have f := adjust_identity u j
    dsimp only [j] at f
    rw [f]
    dsimp only [u]
    ring
  have total : ∑ i, w i = 1 := by simpa [allOn,e] using hit ∅ (by simp)
  have denom : HasDenominator (Fintype.card D) w := by
    rw [c]
    intro i
    have a : OnGrid b (w i) ∧ 0 ≤ w i := by
      cases i with
      | inl s => exact ⟨(reserve_grid h).add (adjust_grid grid s),nonneg s⟩
      | inr x => exact l x
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using a.1.nat a.2
  obtain ⟨f,tbl⟩ := p.sample total denom
  refine ⟨out ∘ f,fun a b => ?_⟩
  have x := α.group_on f univ (fun _ => mem_univ _) (fun i => allOn a (out i))
  rw [tbl,hit a b] at x
  exact x.symm

end BitMoments

end Rati.Condensation.Law.Marginal
