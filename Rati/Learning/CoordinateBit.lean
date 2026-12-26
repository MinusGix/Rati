/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Minimax

/-!
# How much binary uncertainty survives a channel?

The square of the Bhattacharyya coefficient controls the average
posterior variance, even for unnormalized prior weights and outcomes
of probability zero. This gives a family of upper bounds on the mass
of a correct guess.
-/

noncomputable section
namespace Rati.Learning.Coordinate
open Real Set

variable {Y : Type} [Fintype Y] (K : Channel Bool Y ℝ)

/-- Square of the affinity of the two output laws. -/
def retention := bhattacharyya (K false) (K true) ^ 2

theorem retention_range : retention K ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (bhattacharyya_nonneg _ _) (bhattacharyya_le_one _ _)⟩

/-- Total mass times the posterior variance of a bit. -/
def uncertainty (u : Bool → ℝ) := u false * u true / (u false + u true)

/-- Mass remaining after a discount for an incorrect guess. -/
def value (q : ℝ) (u : Bool → ℝ) := u false + u true - q * uncertainty u

variable {u : Bool → ℝ} (hu : ∀ b, 0 ≤ u b)

include hu in
theorem uncertainty_nonneg : 0 ≤ uncertainty u :=
  div_nonneg (mul_nonneg (hu _) (hu _)) (add_nonneg (hu _) (hu _))

include hu in
theorem uncertainty_eq : uncertainty u * (u false + u true) = u false * u true := by
  obtain h|h := (add_nonneg (hu false) (hu true)).eq_or_lt
  · rw [← h,mul_zero,show u false = 0 by linarith only [h,hu false,hu true],zero_mul]
  exact div_mul_cancel₀ _ h.ne'

include hu in
theorem uncertainty_le (b : Bool) : uncertainty u ≤ u b := by
  obtain h|h := (add_nonneg (hu false) (hu true)).eq_or_lt
  · simp [uncertainty,← h,hu b]
  rw [uncertainty,div_le_iff₀ h]
  cases b <;> nlinarith only [sq_nonneg (u false),sq_nonneg (u true)]

include hu in
theorem guess (q : ℝ) (hq : 0 ≤ q) (b : Bool) :
    u b + (1-q) * u (!b) ≤ value q u := by
  unfold value
  have t := mul_le_mul_of_nonneg_left (uncertainty_le hu (!b)) hq
  cases b <;> simp only [Bool.not_true,Bool.not_false] at * <;> linarith only [t]

include hu in
theorem value_nonneg {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ value q u :=
  (add_nonneg (hu false) (mul_nonneg (sub_nonneg.mpr hq.2) (hu _))).trans
    (guess hu q hq.1 false)

def observe (u : Bool → ℝ) (y : Y) (b : Bool) := u b * K b y

include hu in
theorem posterior (y : Y) (b : Bool) : 0 ≤ observe K u y b :=
  mul_nonneg (hu b) ((K b).nonneg y)

theorem total (u : Bool → ℝ) :
    ∑ y, (observe K u y false + observe K u y true) = u false + u true := by
  simp only [observe,Finset.sum_add_distrib,← Finset.mul_sum,(K false).sum_eq_one,
    (K true).sum_eq_one,mul_one]

include hu in
/-- Averaging over all observations keeps at least the indicated
fraction of uncertainty. The proof uses Cauchy–Schwarz. -/
theorem remains : retention K * uncertainty u ≤ ∑ y, uncertainty (observe K u y) := by
  obtain h|h := (add_nonneg (hu false) (hu true)).eq_or_lt
  · rw [uncertainty,← h,div_zero,mul_zero]
    exact Finset.sum_nonneg fun y _ => uncertainty_nonneg (posterior K hu y)
  have c := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun y => √(K false y * K true y) * √(u false * u true))
    (f := fun y => uncertainty (observe K u y))
    (g := fun y => observe K u y false + observe K u y true)
    (fun y _ => uncertainty_nonneg (posterior K hu y))
    (fun y _ => add_nonneg (posterior K hu y false) (posterior K hu y true))
    (fun y _ => by
      rw [uncertainty_eq (posterior K hu y),mul_pow,
        sq_sqrt (mul_nonneg ((K false).nonneg _) ((K true).nonneg _)),
        sq_sqrt (mul_nonneg (hu _) (hu _))]
      unfold observe
      exact le_of_eq (by ring))
  rw [← Finset.sum_mul,mul_pow,sq_sqrt (mul_nonneg (hu _) (hu _)),total] at c
  apply le_of_mul_le_mul_right _ h
  rw [mul_assoc,uncertainty_eq hu]
  exact c

include hu in
theorem average_value {q : ℝ} (hq : 0 ≤ q) :
    ∑ y, value q (observe K u y) ≤ value (q * retention K) u := by
  unfold value
  rw [Finset.sum_sub_distrib,total,← Finset.mul_sum,mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (remains K hu) hq) _

/-- The same retained variance used for recovery bounds certifies how
much conditional entropy remains for any binary prior. -/
theorem entropy_floor (p : ProbDist Bool ℝ) :
    4 * log 2 * (retention K * uncertainty p.prob) ≤ condEntropy p K := by
  rw [condEntropy_bool_sum]
  refine (mul_le_mul_of_nonneg_left (remains K p.nonneg)
    (mul_nonneg (by norm_num) (log_nonneg (by norm_num)))).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ =>
    binary_mass_lower (posterior K p.nonneg y false) (posterior K p.nonneg y true)

/-- The same affinity gives a two-sided information bound at every
sample size. Both endpoints also hold for zero samples. -/
theorem information_interval (T : ℕ) :
    let z := bhattacharyya (K false) (K true)
    mutualInfo ProbDist.uniform (K.iid T) ∈
      Icc (log 2 * (1 - z ^ T)) (log 2 * (1 - (z ^ 2) ^ T)) := by
  refine ⟨mutualInfo_iid_bool_uniform_bound K T,?_⟩
  have e : uncertainty (ProbDist.uniform (α := Bool) (R := ℝ)).prob = 1 / 4 := by
    norm_num [uncertainty,ProbDist.uniform_apply]
  have k := entropy_floor (K.iid T) ProbDist.uniform
  have b : retention (K.iid T) = (bhattacharyya (K false) (K true) ^ 2) ^ T := by
    change bhattacharyya ((K false).iid T) ((K true).iid T) ^ 2 = _
    rw [bhattacharyya_iid,← pow_mul,← pow_mul,mul_comm T]
  rw [b,e] at k
  rw [mutualInfo,entropy_uniform,Fintype.card_bool,Nat.cast_ofNat]
  linarith only [k]

end Rati.Learning.Coordinate
