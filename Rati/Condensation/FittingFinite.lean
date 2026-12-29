/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingCriterion

/-!
# A finite family of upper estimates

If the active linear estimates coincide, the inactive estimates
are separated by a positive gap at this law. Their contribution
to the total expected fitting error is bounded independently of
sample length.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

def BoundedBias (f : ProbDist E ℝ → ℝ) (P : ProbDist E ℝ) : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) [NeZero n], bias f P n ≤ C

theorem BoundedBias.no_gap (h : BoundedBias f P) : ¬ RootGap f P := by
  obtain ⟨C,b⟩ := h
  exact Fitting.no_gap fun ε e => ⟨C,fun n _ =>
    (b n).trans (le_add_of_nonneg_left (by positivity))⟩

theorem bounded_of_upper (a : μ.p.expect g = f μ.p) (C : ℝ)
    (h : ∀ Q : ProbDist E ℝ, f Q ≤ Q.expect g + C * chi Q.prob μ.p.prob) :
    BoundedBias f μ.p := by
  refine ⟨C * (Fintype.card E - 1),fun n _ => ?_⟩
  have u := (μ.iid n).p.expect_mono fun z => h (Law.empirical z)
  rw [bias,sub_le_iff_le_add,expect_const_mul,add_comm]
  refine (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg n)).trans_eq ?_
  rw [expect_add,empirical_unbiased,a,expect_const_mul,mul_add,mul_left_comm (n:ℝ) C,empirical_chi]

theorem linear_below (u : μ.p.expect l ≤ μ.p.expect g)
    (m : μ.p.expect l = μ.p.expect g → l = g) :
    ∃ C : ℝ, ∀ Q : ProbDist E ℝ, Q.expect l ≤ Q.expect g + C * chi Q.prob μ.p.prob := by
  rcases u.eq_or_lt with e|e
  · exact ⟨0,fun Q => by rw [m e,zero_mul,add_zero]⟩
  let d := fun i => l i - g i
  let v := μ.p.expect g - μ.p.expect l
  let M := μ.p.expect fun i => d i ^ 2
  have p : 0 < v := sub_pos.mpr e
  refine ⟨M / (4*v),fun Q => ?_⟩
  let r := Q.expect d - μ.p.expect d
  have k : r ^ 2 ≤ chi Q.prob μ.p.prob * M := shift_square μ Q d
  have z : r - v ≤ M / (4 * v) * chi Q.prob μ.p.prob := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [k,sq_nonneg (r - 2*v)]
  have b : r - v = Q.expect l - Q.expect g := by
    simp only [r,d,v,expect_sub]
    ring
  exact sub_le_iff_le_add'.mp (b ▸ z)

theorem finite_upper {A : Type} [Finite A] (s : A → E → ℝ)
    (a : μ.p.expect g = f μ.p) (l : ∀ i, μ.p.expect (s i) ≤ f μ.p)
    (e : ∀ i, μ.p.expect (s i) = f μ.p → s i = g)
    (u : ∀ Q : ProbDist E ℝ, ∃ i, f Q ≤ Q.expect (s i)) : BoundedBias f μ.p := by
  obtain ⟨i,_⟩ := u μ.p
  have : Nonempty A := ⟨i⟩
  let _ := Fintype.ofFinite A
  choose C h using fun j => linear_below ((l j).trans_eq a.symm) (fun t => e j (t.trans a))
  obtain ⟨j,_,m⟩ := Finset.exists_max_image Finset.univ C Finset.univ_nonempty
  apply bounded_of_upper a (C j)
  intro Q
  obtain ⟨v,b⟩ := u Q
  exact (b.trans (h v Q)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (m v (Finset.mem_univ v)) (chi_nonneg μ Q.prob)))

end Rati.Condensation.TwoReader.Histogram.Fitting
