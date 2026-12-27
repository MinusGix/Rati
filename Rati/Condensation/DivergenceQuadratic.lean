/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LocalLikelihood

/-!
# Quadratic bounds on relative entropy in a multiplicative neighborhood

Two applications of the mean value theorem keep both constants
sharp at the reference law.
-/

noncomputable section
namespace Rati.Condensation.Law.Relative
open Real Set Rati.Learning

variable {x y a b t : ℝ}

private theorem interval_ratio {f f' g g' : ℝ → ℝ}
    (u : x ∈ Icc a b) (v : y ∈ Icc a b) (l : x ≠ y)
    (d : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (e : ∀ z ∈ Icc a b, HasDerivAt g (g' z) z) :
    ∃ z ∈ Icc a b, z ≠ y ∧ (g x - g y) * f' z = (f x - f y) * g' z := by
  have h {i j} (p : i ∈ Icc a b) (q : j ∈ Icc a b) (k : i < j) :
      ∃ z ∈ Ioo i j, (g j - g i) * f' z = (f j - f i) * g' z := by
    have m : Icc i j ⊆ Icc a b := Icc_subset_Icc p.1 q.2
    exact exists_ratio_hasDerivAt_eq_ratio_slope f f' k
      (fun z r => (d z (m r)).continuousAt.continuousWithinAt)
      (fun z r => d z (m (Ioo_subset_Icc_self r)))
      g g' (fun z r => (e z (m r)).continuousAt.continuousWithinAt)
      (fun z r => e z (m (Ioo_subset_Icc_self r)))
  rcases lt_or_gt_of_ne l with w|w
  · obtain ⟨z,k,m⟩ := h u v w
    exact ⟨z,⟨u.1.trans k.1.le,k.2.le.trans v.2⟩,k.2.ne,by linarith only [m]⟩
  obtain ⟨z,k,m⟩ := h v u w
  exact ⟨z,⟨v.1.trans k.1.le,k.2.le.trans u.2⟩,k.1.ne',m⟩

def remainder (x y : ℝ) := x * (log x - log y) - x + y

theorem remainder_at (h : 0 < a) (u : x ∈ Icc a b) (v : y ∈ Icc a b) :
    ∃ z ∈ Icc a b, 2*z * remainder x y = (x-y)^2 := by
  by_cases w : x = y
  · exact ⟨x,u,by simp [remainder,w]⟩
  have d (z : ℝ) (h' : z ∈ Icc a b) :
      HasDerivAt (fun t => remainder t y) (log z - log y) z := by
    have p := h.trans_le h'.1
    have k := hasDerivAt_id' z
    unfold remainder
    convert! (((k.mul ((hasDerivAt_log p.ne').sub_const (log y))).sub k).add_const y) using 1
    field_simp
    ring
  have e (z : ℝ) (_ : z ∈ Icc a b) : HasDerivAt (fun t => (t-y)^2) (2*(z-y)) z := by
    simpa using! ((hasDerivAt_id' z).sub_const y).pow 2
  obtain ⟨c,r,g,j⟩ := interval_ratio u v w d e
  have s (z : ℝ) (k : z ∈ Icc a b) := hasDerivAt_log (h.trans_le k.1).ne'
  obtain ⟨z,k,_,m⟩ := interval_ratio r v g s (fun t _ => hasDerivAt_id' t)
  have t : remainder y y = 0 := by simp [remainder]
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero,t] at j
  simp only [mul_one,← div_eq_mul_inv] at m
  rw [← m] at j
  refine ⟨z,k,?_⟩
  have l := h.trans_le k.1
  field_simp at j
  linarith only [j]

def close (t x y : ℝ) := x ∈ Icc ((1-t)*y) ((1+t)*y)

theorem close.bounds (v : close t x y) (p : 0 < y) (u : t ∈ Ioo (0 : ℝ) 1) :
    (x-y)^2 / y ≤ 2 * (1+t) * remainder x y ∧
    2 * (1-t) * remainder x y ≤ (x-y)^2 / y := by
  have j := mul_pos (sub_pos.mpr u.2) p
  have w : y ∈ Icc ((1-t)*y) ((1+t)*y) := by
    constructor <;> linarith only [mul_pos u.1 p]
  obtain ⟨z,k,e⟩ := remainder_at j v w
  have r : 0 ≤ remainder x y := nonneg_of_mul_nonneg_right
    (e.trans_ge (sq_nonneg _)) (mul_pos zero_lt_two (j.trans_le k.1))
  rw [div_le_iff₀ p,le_div_iff₀ p]
  constructor <;> linarith only [e,mul_le_mul_of_nonneg_right k.1 r,
    mul_le_mul_of_nonneg_right k.2 r]

variable {E F : Type} [Fintype E] [Fintype F]

def divergence (q p : E → ℝ) := ∑ x, remainder (q x) (p x)

def chi (q p : E → ℝ) := ∑ x, (q x - p x)^2 / p x

theorem divergence_bounds {p q : E → ℝ} (v : ∀ x, close t (q x) (p x))
    (h : ∀ x, 0 < p x) (u : t ∈ Ioo (0 : ℝ) 1) :
    chi q p ≤ 2 * (1+t) * divergence q p ∧
    2 * (1-t) * divergence q p ≤ chi q p := by
  unfold chi divergence
  rw [Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun x _ => ((v x).bounds (h x) u).1,
    Finset.sum_le_sum fun x _ => ((v x).bounds (h x) u).2⟩

theorem divergence_mass (ν : Law F) (z : F → E) (p : E → ℝ) (j : ∑ x, p x = 1) :
    divergence (ν.mass z) p = ν.p.expect (fun v => -log (p (z v))) - ν.H z := by
  rw [divergence,H,ProbDist.expect,← ν.group_on z Finset.univ (fun _ => Finset.mem_univ _)
    (fun x => -log (p x)),← ν.group_on z Finset.univ (fun _ => Finset.mem_univ _)
    (fun x => -log (ν.mass z x))]
  simp only [remainder,mul_sub,mul_neg,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_neg_distrib,j,ν.mass_sum]
  ring

theorem divergence_eq {q : E → ℝ} (v : q ∈ Seed.weights E) (p : Law E) :
    divergence q p.p.prob = Local.mean p q := by
  obtain ⟨G,i,ν,z,rfl⟩ := Seed.support v
  rw [divergence_mass ν z _ p.p.sum_eq_one,Local.mean_mass]

theorem divergence_cont (p : E → ℝ) : Continuous (fun q => divergence q p) := by
  unfold divergence
  refine continuous_finsetSum _ fun x _ => ?_
  have k (q : E → ℝ) : remainder (q x) (p x) =
      q x * log (q x) - q x * log (p x) - q x + p x := by
    unfold remainder
    ring
  simp only [k]
  exact ((((continuous_apply x).mul_log).sub
    ((continuous_apply x).mul continuous_const)).sub (continuous_apply x)).add continuous_const

omit [Fintype F] in
theorem close.mass {p q : E → ℝ} (v : ∀ x, close t (q x) (p x)) (z : E → F) (j : F) :
    close t (Weighted.mass q z j) (Weighted.mass p z j) := by
  classical
  unfold close Weighted.mass
  rw [mem_Icc,Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _ <;> split
  · exact (v i).1
  · simp
  · exact (v i).2
  · simp

end Rati.Condensation.Law.Relative
