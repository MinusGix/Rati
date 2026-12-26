/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelCosts

/-!
# Two one-bit tests dominate all pairs of separate messages

The alphabet and support sizes never enter the inequalities. The
reduced laws need only one event each, possibly of a different mass.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J)

/-- A fair bit makes the sum of the two conditional rates twice
the probability of a mark. -/
def width (u : I → Bool) := rate x u false + rate x u true

theorem width_nonneg (u : I → Bool) : 0 ≤ width x u :=
  add_nonneg (rate_mem _ _ _).1 (rate_mem _ _ _).1

theorem width_eq (u : I → Bool) : width x u = 2*x.marginal.mass u true := by
  have h := average x u (fun _ => 1)
  simp only [mul_one] at h
  have k : x.marginal.mass u true = (rate x u false + rate x u true) / 2 := by
    rw [← h,Law.mass]
    exact Finset.sum_congr rfl (fun i _ => by cases u i <;> simp)
  rw [width,k,mul_div_cancel₀ _ two_ne_zero]

/-- A width realizable by a single binary question on the given
axis. A question may use different mask sets on the two bit values. -/
def Width (x : Axis I) (q : ℝ) := q ≤ 1 ∧ ∃ u, width x u = q

theorem Width.zero : Width x 0 :=
  ⟨zero_le_one,fun _ => false,by simp [width_eq,Law.mass]⟩

theorem Width.one : Width x 1 :=
  ⟨le_rfl,x.bit,by rw [width_eq,x.fair]; norm_num⟩

theorem Width.bounds {q : ℝ} (h : Width x q) : q ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨le,u,rfl⟩ := h
  exact ⟨width_nonneg x u,le⟩

theorem miss_mass (f : I → A) (a : A) :
    width x (miss f a) = 2 * (1 - x.marginal.mass f a) := by
  rw [width_eq]
  congr 1
  rw [eq_sub_iff_add_eq,Law.mass,Law.mass,← Finset.sum_add_distrib,← x.marginal.p.sum_eq_one]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i = a <;> simp [miss,hit,h]

omit [Fintype I] in
theorem miss_factors (f : I → A) (a : A) : Function.FactorsThrough (miss f a) f :=
  fun i j e => by
    by_cases h : f j = a
    · simp [miss,hit,h,e.trans h]
    · simp [miss,hit,h,show f i ≠ a from fun q => h (e.symm.trans q)]

theorem miss_charge (f : I → A) (a : A) (small : width x (miss f a) ≤ 1) :
    side n.p (width x (miss f a)) ≤ charge n x y f := by
  have h := (refinement n x y (miss_factors f a)).1
  rw [charge_flag] at h
  exact (single_floor n (rate_mem _ _ _).1 (rate_mem _ _ _).1 small).trans h

/-- The two rates give the full cost vector when only one common bit
is eligible. The first reader pays for the second mark and vice versa. -/
def markCosts (q r : ℝ) : ℝ × ℝ × ℝ :=
  (side n.p r,side n.p q,joint n.p q r)

variable [Finite A] [Finite B] (f : I → A) (g : J → B)

theorem reduce_at {a : A} {b : B}
    (l : width x (miss f a) ≤ 1) (r : width y (miss g b) ≤ 1) :
    markCosts n (width x (miss f a)) (width y (miss g b)) ≤ tableCosts n x y (send f g) := by
  refine ⟨(miss_charge n y x g b r).trans_eq (first_cost n x y f g).symm,
    (miss_charge n x y f a l).trans_eq (second_cost n x y f g).symm,?_⟩
  exact (rect_minimum n (rate_mem _ _ _).1 (rate_mem _ _ _).1 l
    (rate_mem _ _ _).1 (rate_mem _ _ _).1 r).trans (silent n x y f g a b)

/-- All three budgets can only improve. If one message costs more than
the entire bit, reveal that bit alone. Otherwise use the complementary
masses of two frequent local labels. -/
theorem reduce_widths :
    ∃ q, Width x q ∧ ∃ r, Width y r ∧
      markCosts n q r ≤ tableCosts n x y (send f g) := by
  have j := joint_nonneg n x y f g
  have z : side n.p 0 = 0 := by simp [side]
  rcases le_total (charge n x y f) (binEntropy n.p) with u|u
  swap
  · refine ⟨1,Width.one x,0,Width.zero y,?_⟩
    rw [markCosts,side_one,z,joint_one]
    exact ⟨(charge_nonneg n y x g).trans_eq (first_cost n x y f g).symm,
      u.trans_eq (second_cost n x y f g).symm,j⟩
  rcases le_total (charge n y x g) (binEntropy n.p) with v|v
  swap
  · refine ⟨0,Width.zero x,1,Width.one y,?_⟩
    rw [markCosts,side_one,z,joint_swap,joint_one]
    exact ⟨v.trans_eq (first_cost n x y f g).symm,
      (charge_nonneg n x y f).trans_eq (second_cost n x y f g).symm,j⟩
  obtain ⟨a,ha⟩ := popular n x y u
  obtain ⟨b,hb⟩ := popular n y x v
  have l : width x (miss f a) ≤ 1 := by rw [miss_mass]; linarith only [ha]
  have r : width y (miss g b) ≤ 1 := by rw [miss_mass]; linarith only [hb]
  exact ⟨_,⟨l,_,rfl⟩,_,⟨r,_,rfl⟩,reduce_at n x y f g l r⟩

theorem reduce :
    ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1,
      markCosts n q r ≤ tableCosts n x y (send f g) := by
  obtain ⟨_,u,_,v,h⟩ := reduce_widths n x y f g
  exact ⟨_,u.bounds x,_,v.bounds y,h⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
