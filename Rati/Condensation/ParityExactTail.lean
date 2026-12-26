/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWrongSet
import Rati.Condensation.SampleUnion

/-!
# Exact recovery with a bound sensitive to each report frequency

The probability that even one maximizing rule gets a bit wrong
on a possible report is bounded by a product over occupied names.
The unknown orientation is common to both readers.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable [Fintype X]

def missed {N : ℕ} [NeZero N] (x : Bool → E → X) (b : E → Bool × Bool) (w : Fin N → E) :=
  ∃ c, Best (table x w) c ∧ ∀ k, (orientBy k ∘ applyRule c x) ≠ b

/-- A possible mistake pays for the whole mass of its local report. -/
def charge (μ : Law E) (x : Bool → E → X) (n : Noise) (N : ℕ) (z : Bool × X) :=
  if 0 < weight μ x z then decay N (1 - 2 * n.p) (weight μ x z) else 0

omit [Fintype X] in
theorem charge_nonneg (μ : Law E) (x : Bool → E → X) (n : Noise) (N : ℕ) (z : Bool × X) :
    0 ≤ charge μ x n N z := by
  unfold charge
  split
  · exact (decay_pos _ _ _).le
  exact le_rfl

theorem charges (n : Noise) (N : ℕ) (b : E → Bool × Bool) {u : Bool × X → Bool}
    (h : Supported μ x u) :
    (∏ i, if u i then charge μ x n N i else 1) =
      decay N (1 - 2 * n.p) (errors μ b (changeBits b x u)) := by
  rw [change_cost,decay,mul_comm _ (∑ _, _),Finset.sum_mul,Finset.sum_div,exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases t : u i
  · simp
  simp only [ite_true,charge,ite_eq_left (h i t),decay]
  rw [mul_comm (weight μ x i)]

variable (N : ℕ) [NeZero N]

private def Bad (n : Noise) (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool)
    (u : Bool × X → Bool) (w : Fin N → E) :=
  let a := changeBits b x u
  Supported μ x u ∧ a ≠ b ∧ errors μ b a ≤ 1 ∧
    (1 - 2 * n.p) * errors μ b a ≤ cov μ.p b - cov μ.p a ∧
    cov (empirical w) b ≤ cov (empirical w) a

theorem exact_tail (e : Experiment n μ x b) :
    (μ.iid N).chance (missed x b) ≤ 5 * ((∏ i, (1 + charge μ x n N i)) - 1) := by
  have cover (w : Fin N → E) (h : missed x b w) : ∃ u, Bad N n μ x b u w := by
    obtain ⟨c,best,ne⟩ := h
    obtain ⟨k,le,r⟩ := align μ b (applyRule c x)
    obtain ⟨u,s,eq⟩ := change_exists e c k
    refine ⟨u,?_⟩
    dsimp only [Bad]
    rw [eq]
    refine ⟨s,ne k,le,aligned e c k r,?_⟩
    rw [flip_cov,measured]
    exact best_dominates N e best
  refine ((μ.iid N).chance_mono cover).trans
    ((μ.iid N).subset_bound _ _ _ (fun w h => h.2.1 (change_none x b)) ?_)
  intro u _
  by_cases good : ∃ w, Bad N n μ x b u w
  · obtain ⟨_,s,_,le,h,_⟩ := good
    rw [charges n N b s]
    refine le_trans ?_ (compete e (signal_range n) h N le)
    exact (μ.iid N).chance_mono fun w bad => by linarith only [bad.2.2.2.2]
  rw [(μ.iid N).chance_zero (not_exists.mp good)]
  refine mul_nonneg (by norm_num) (Finset.prod_nonneg fun z _ => ?_)
  split
  · exact charge_nonneg _ _ _ _ _
  norm_num

/-- The simpler sum bound remains valid at every sample size. -/
theorem exact_sum (e : Experiment n μ x b) :
    (μ.iid N).chance (missed x b) ≤ 10 * ∑ i, charge μ x n N i := by
  let q := charge μ x n N
  let z := ∑ i, q i
  have nn (i) : 0 ≤ q i := charge_nonneg _ _ _ _ _
  have lo : 0 ≤ z := Finset.sum_nonneg fun i _ => nn i
  rcases le_total z 1 with small|large
  · have h : ∏ i, (1 + q i) ≤ exp z := by
      rw [show z = ∑ i, q i from rfl,exp_sum]
      apply Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one (nn i))
      intro i _
      rw [add_comm]
      exact add_one_le_exp _
    have expb := (abs_le.mp (abs_exp_sub_one_sub_id_le
      (show |z| ≤ 1 by rwa [abs_of_nonneg lo]))).2
    refine (exact_tail N e).trans ?_
    change 5 * ((∏ i, (1 + q i)) - 1) ≤ 10 * z
    linarith only [h,expb,mul_le_mul_of_nonneg_left small lo]
  have h : (μ.iid N).chance (missed x b) ≤ 1 := by
    rw [← (μ.iid N).p.expect_const 1]
    apply ProbDist.expect_mono
    intro w
    split <;> norm_num
  change _ ≤ 10 * z
  linarith only [large,h]

/-- The mass lower bound applies only to occupied rows and columns. -/
theorem exact_minimum (e : Experiment n μ x b) {m : ℝ}
    (lo : ∀ i w, m ≤ μ.mass (x i) (x i w)) :
    (μ.iid N).chance (missed x b) ≤
      20 * Fintype.card X * decay N (1 - 2 * n.p) m := by
  have h (z : Bool × X) : charge μ x n N z ≤ decay N (1 - 2 * n.p) m := by
    unfold charge
    split
    · rename_i pos
      obtain ⟨w,hw⟩ : ∃ w, x z.1 w = z.2 := by
        by_contra! no
        simp [weight,mass,no] at pos
      apply decay_anti
      unfold weight
      rw [← hw]
      exact lo _ _
    exact (decay_pos _ _ _).le
  refine (exact_sum N e).trans ((mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i) (by norm_num)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end Rati.Condensation.NoisyParity.Refined.Fit
