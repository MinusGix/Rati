/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ClassRemainders
import Rati.Condensation.ClassAllocation
import Rati.Condensation.HiddenDigits

/-!
# Exact uniform draws at every finite source law

A nontrivial uniform law can be drawn from a finite word exactly
when the source is weakly divisible and the reciprocal alphabet
size belongs to its ring of masses.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D} {N : ℕ}

theorem Mixed.uniform (h : Mixed σ) (p : 0 < N) (b : (N : ℝ)⁻¹ ∈ sourceRing σ) :
    σ.DrawsUniform N := by
  obtain ⟨n,l,z,e,r⟩ := h.remainders p b
  choose s d using fun a => (r a).1
  let μ := σ.iid n
  let j : Fin N := ⟨0,p⟩
  let c (a : ℝ) (i : Fin N) := s a + if i = j then z a else 0
  have v : 0 < (N : ℤ) := by exact_mod_cast p
  have u (a i) : 0 ≤ c a i := by
    have t := d a
    rcases (r a).2 with k|k
    · have m : s a = 0 := (mul_eq_zero.mp (by rw [← t,k,sub_self])).resolve_left v.ne'
      unfold c
      split <;> omega
    have m : |z a| ≤ s a := by
      apply le_of_mul_le_mul_left _ v
      linarith only [k,t,le_abs_self (z a),abs_nonneg (z a),v]
    have := neg_le_abs (z a)
    have := abs_nonneg (z a)
    unfold c
    split <;> omega
  have o (a) : ∑ i, c a i = (cell μ a).card := by
    simp only [c,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq',mem_univ,ite_true]
    exact (sub_eq_iff_eq_add.mp (d a)).symm
  obtain ⟨f,w⟩ := allocate μ c u o
  let m := ∑ a ∈ univ.image μ.p, a * (s a : ℝ)
  have q (i) : μ.mass f i = m := by
    rw [w]
    by_cases a : i = j
    · simp only [c,a,ite_true,Int.cast_add,mul_add,sum_add_distrib]
      exact add_eq_left.mpr e
    simp [c,a,m]
  have y := μ.mass_sum f
  simp only [q,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at y
  exact ⟨n,l,f,fun i => (q i).trans (eq_inv_of_mul_eq_one_right y)⟩

theorem recurring_of_draws
    (h : ∀ r : ℕ, ∃ (n : ℕ) (f : (Fin n → E) → D), IsolatedDraw σ κ r f)
    (d : D) : Recurring σ (κ.p d) := by
  classical
  intro r
  obtain ⟨n,f,a⟩ := h r
  exact ⟨n,fun w => decide (f w = d),by simpa only [hit,decide_eq_true_eq] using a d⟩

/-- The same test applies to rational, algebraic and transcendental sources. -/
theorem uniform_iff (σ : Law E) (a : 1 < N) :
    σ.DrawsUniform N ↔ Mixed σ ∧ (N : ℝ)⁻¹ ∈ sourceRing σ := by
  have l : 0 < N := by omega
  refine ⟨fun h => ?_,fun v => v.1.uniform l v.2⟩
  let _ : NeZero N := ⟨l.ne'⟩
  obtain ⟨L,_,i⟩ := Table.hidden_draw h
  have t : Recurring σ (N : ℝ)⁻¹ := by
    have b := recurring_of_draws (κ := Table.digits N 1)
      (σ := σ) (fun r => by
        obtain ⟨f,g⟩ := i 1 (r+1) (by omega)
        exact ⟨_,f,g.mono (Nat.le_succ _)⟩) (fun _ => 0)
    simpa [Table.digits,iid_apply,uniformOn_uniform.value] using b
  exact ⟨t.mixed (by positivity) (by simpa using a.ne'),t.mem⟩

end Rati.Condensation.Law.Marginal.Arithmetic
