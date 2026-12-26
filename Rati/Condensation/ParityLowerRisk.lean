/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityConvention

/-!
# Lower bounds on learning noisy parity partitions

The estimator may use the entire ordered sample, randomize and
know the experiment family, the index frequencies and the noise.
Only the vector of local bit conventions is unknown.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit.Indexed
open Real Set TwoReader Masks Words Law Rati.Learning Rati.Learning.Coordinate

variable {I : Type} [Fintype I] (n : Noise) (α : Law I) (o : I)
  [DecidableEq I] (N : ℕ) (M : Channel (Fin N → Datum I) (Labeling I) ℝ)

/-- Residual uncertainty about the convention for coordinate i. -/
def residual (i : I) := (1 - α.p i * (1 - 2 * n.p)^2) ^ N / 4

open Classical in
def success (θ : I → Bool) (c : Labeling I) : ℝ :=
  if ∃ k, orientBy k ∘ applyRule c (view o) = truth θ then 1 else 0

/-- Under uniform conventions the probability of getting every occupied
label right, up to a common reversal. -/
theorem exact_bound :
    average α.p (channel n) N M (success o) ≤ ∏ i, (1 - residual n α N i) := by
  have h := simultaneous α.p (channel n) N M (decode o false)
  simp only [factor_eq] at h
  refine le_trans ?_ h
  apply average_mono
  intro θ c
  unfold success
  split
  · rename_i yes
    obtain ⟨k,e⟩ := yes
    rw [ite_eq_left (exact o θ c e false)]
  split <;> norm_num

/-- Lower bound for the expected sum of the two out-of-sample
bit error probabilities, after choosing the best common orientation. -/
theorem mean_bound :
    (∑ i, α.p i * residual n α N i) ≤ average α.p (channel n) N M (error n α o) := by
  have h (l) := weighted α.p (channel n) N M (decode o l) α.p.nonneg
  simp only [factor_eq] at h
  refine le_trans ?_ (average_mono α.p (channel n) N M (reduce n α o))
  rw [average_half]
  unfold residual
  linarith only [h false,h true]

private theorem half_exp {r a b : ℝ} (h : (a + b) / 2 ≤ r) {s : ℝ} (hs : 0 ≤ s) :
    exp (-s * r) ≤ (exp (-s*a) + exp (-s*b)) / 2 := by
  have u := mul_le_mul_of_nonneg_left h hs
  refine le_trans (exp_le_exp.mpr (show -s*r ≤ (-s*a/2) + (-s*b/2)
    by linarith only [u])) ?_
  have sq (x : ℝ) : exp x = exp (x/2) ^ 2 := by
    rw [pow_two,← exp_add,add_halves]
  rw [exp_add,sq (-s*a),sq (-s*b)]
  nlinarith only [sq_nonneg (exp (-s*a/2) - exp (-s*b/2))]

/-- A lower tail bound for the same error, permitting inexact recovery. -/
theorem transform_bound {s : ℝ} (hs : 0 ≤ s) :
    average α.p (channel n) N M (fun θ c => exp (-s * error n α o θ c)) ≤
      ∏ i, (1 - (1 - exp (-s * α.p i)) * residual n α N i) := by
  let d := fun i => s * α.p i
  have le (l) := transform α.p (channel n) N M (decode o l)
    (show ∀ i, 0 ≤ d i from fun i => mul_nonneg hs (α.pos i).le)
  have res (θ c : I → Bool) : -loss d θ c = -s * loss α.p θ c := by
    simp only [loss,d,Finset.mul_sum,← Finset.sum_neg_distrib,mul_assoc,neg_mul]
  simp only [res,d,factor_eq,neg_mul] at le
  have cmp (θ c) := half_exp (reduce n α o θ c) hs
  refine le_trans (average_mono α.p (channel n) N M cmp) ?_
  rw [average_half]
  simp only [residual,neg_mul,← mul_div_assoc]
  linarith only [le false,le true]

omit [DecidableEq I] in
theorem residual_range (i : I) : residual n α N i ∈ Icc (0 : ℝ) (1/4) := by
  have a := factor_range α.p (channel n) i
  rw [factor_eq] at a
  exact ⟨div_nonneg (pow_nonneg a.1 _) (by norm_num),
    div_le_div_of_nonneg_right (pow_le_one₀ a.1 a.2) (by norm_num)⟩

omit [DecidableEq I] in
private theorem discount {h : I → ℝ} (le : ∀ i, h i ≤ 1) :
    (∏ i, (1 - h i)) ≤ exp (-(∑ i, h i)) := by
  rw [← Finset.sum_neg_distrib,exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (le i))
  intro i _
  simpa only [sub_eq_add_neg,add_comm] using add_one_le_exp (- h i)

theorem exact_exp :
    average α.p (channel n) N M (success o) ≤ exp (-∑ i, residual n α N i) :=
  (exact_bound n α o N M).trans (discount (fun i => by
    linarith only [(residual_range n α N i).2]))

open Classical in
def close (t : ℝ) (θ : I → Bool) (c : Labeling I) : ℝ :=
  if error n α o θ c ≤ t then 1 else 0

theorem near_exp (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    average α.p (channel n) N M (close n α o t) ≤
      exp (s*t - ∑ i, (1 - exp (-s * α.p i)) * residual n α N i) := by
  have h (θ : I → Bool) (c) :
      close n α o t θ c ≤ exp (s*t) * exp (-s * error n α o θ c) := by
    unfold close
    split
    · rename_i lo
      rw [← exp_add,one_le_exp_iff]
      linarith only [mul_le_mul_of_nonneg_left lo hs]
    exact mul_nonneg (exp_pos _).le (exp_pos _).le
  refine le_trans (average_mono α.p (channel n) N M h) ?_
  rw [average_scale,sub_eq_add_neg,exp_add]
  refine mul_le_mul_of_nonneg_left ((transform_bound n α o N M hs).trans (discount ?_))
    (exp_pos _).le
  intro i
  have r := residual_range n α N i
  linarith only [r.2,mul_nonneg (exp_pos (-s * α.p i)).le r.1]

end Rati.Condensation.NoisyParity.Refined.Fit.Indexed
