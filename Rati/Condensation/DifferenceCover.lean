/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.UniformImage
import Rati.Condensation.TaggedSignals

/-!
# Cover a finite group by differences

If the probability of a collision of two independent images is
less than twice the uniform value, every group element occurs as
a difference. A random family with uniform differences between
distinct inputs has a small expected excess over this value.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F G U : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype U]
    {μ : Law E} {ν : Law F} {σ : Law G} {ρ : Law U}

namespace Difference

private theorem square (p : G → ℝ) :
    (∑ y, p y)^2 ≤ Fintype.card G * ∑ y, (p y)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ)) p

def excess (ρ : Law U) (f : U → G) :=
  (Fintype.card G : ℝ) * (∑ y, (ρ.mass f y)^2) - 1

theorem nonneg (ρ : Law U) (f : U → G) : 0 ≤ excess ρ f := by
  have a := square (ρ.mass f)
  rw [ρ.mass_sum,one_pow] at a
  exact sub_nonneg.mpr a

theorem cover [AddCommGroup G] {f : U → G} (a : excess ρ f < 1) (g : G) :
    ∃ i j, f i - f j = g := by
  by_contra! b
  let p := ρ.mass f
  have e (y : G) : (p y + p (y+g))^2 = (p y)^2 + (p (y+g))^2 := by
    rcases (ρ.mass_nonneg f y).eq_or_lt with h|h
    · rw [show p y = 0 from h.symm,zero_add,zero_pow (by decide : 2 ≠ 0),zero_add]
    obtain ⟨j,rfl⟩ := (ρ.mass_pos_iff f y).mp h
    have z : p (f j + g) = 0 := by
      refine (ρ.mass_nonneg f _).eq_or_lt.resolve_right (fun h => ?_) |>.symm
      obtain ⟨i,v⟩ := (ρ.mass_pos_iff f _).mp h
      exact b i j (by rw [v,add_sub_cancel_left])
    simp [z]
  have h := square fun y => p y + p (y+g)
  have s : ∑ y, p y = 1 := ρ.mass_sum _
  have t : ∑ y, p (y+g) = 1 := (Equiv.sum_comp (Equiv.addRight g) p).trans s
  have q : ∑ y, (p (y+g))^2 = ∑ y, (p y)^2 :=
    Equiv.sum_comp (Equiv.addRight g) (fun y => (p y)^2)
  simp only [e,Finset.sum_add_distrib,s,t,q] at h
  unfold excess at a
  unfold p at h
  linarith only [a,h]

private theorem average (μ : Law E) (ρ : Law U) (f : E → U → ℝ) :
    μ.p.expect (fun x => ρ.p.expect (f x)) = ρ.p.expect (fun i => μ.p.expect (fun x => f x i)) := by
  simp only [ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [AddCommGroup G] {f : E → U → G}

theorem mean (u : ρ.IsUniform)
    (h : ∀ i j, i ≠ j → μ.mass (fun a => f a i - f a j) 0 = (Fintype.card G : ℝ)⁻¹) :
    μ.p.expect (fun a => excess ρ (f a)) ≤ (Fintype.card G : ℝ) / Fintype.card U := by
  classical
  let g := (Fintype.card G : ℝ)
  let m := (Fintype.card U : ℝ)
  let d (a : E) (j i : U) : ℝ := if f a i - f a j = 0 then 1 else 0
  have p (a : E) : (∑ y, (ρ.mass (f a) y)^2) =
      ρ.p.expect (fun j => ρ.p.expect (d a j)) := by
    simp_rw [sq,ρ.group_on (f a) _ (fun _ => Finset.mem_univ _) (ρ.mass (f a))]
    simp [ProbDist.expect,d,mass,mul_ite,sub_eq_zero]
  have v (j : U) : μ.p.expect (fun a => ρ.p.expect (d a j)) ≤ g⁻¹ + m⁻¹ := by
    rw [average μ ρ (fun a => d a j)]
    have o (i : U) : μ.p.expect (fun a => d a j i) ≤ g⁻¹ + (if i = j then 1 else 0) := by
      by_cases b : i = j
      · simp [d,b,ProbDist.expect_const,g]
      rw [ite_eq_right b,add_zero]
      apply le_of_eq
      simpa only [d,ProbDist.expect,mul_ite,mul_one,mul_zero,mass,g] using h i j b
    refine (ρ.p.expect_mono o).trans_eq ?_
    rw [ProbDist.expect_add,ProbDist.expect_const]
    simp [ProbDist.expect,mul_ite,u.value,m]
  simp only [excess,p,ProbDist.expect_sub,ProbDist.expect_const_mul,ProbDist.expect_const]
  rw [average μ ρ (fun a j => ρ.p.expect (d a j))]
  have o := (ρ.p.expect_mono v).trans_eq (ρ.p.expect_const _)
  refine (sub_le_sub (mul_le_mul_of_nonneg_left o (Nat.cast_nonneg _)) le_rfl).trans_eq ?_
  have t : 0 < g := Nat.cast_pos.mpr Fintype.card_pos
  change g * (g⁻¹ + m⁻¹) - 1 = g / m
  rw [mul_add,mul_inv_cancel₀ t.ne',div_eq_mul_inv,add_sub_cancel_left]

end Difference

/-- A single draw avoids every event certified by nonnegative
costs whose total expectation is less than one. -/
theorem below_one {I : Type} [Fintype I] {b : ℝ} (μ : Law E) (f : I → E → ℝ)
    (pos : ∀ i x, 0 ≤ f i x) (m : ∀ i, μ.p.expect (f i) ≤ b)
    (c : Fintype.card I * b < 1) : ∃ x, ∀ i, f i x < 1 := by
  by_contra! h
  have k (x) : 1 ≤ ∑ i, f i x := by
    obtain ⟨i,b⟩ := h x
    exact b.trans (Finset.single_le_sum (fun j _ => pos j x) (Finset.mem_univ i))
  have y := μ.p.expect_mono k
  rw [ProbDist.expect_const,← μ.sum_expect] at y
  have t := y.trans (Finset.sum_le_sum fun i _ => m i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at t
  exact c.not_ge t

end Rati.Condensation.Law
