/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.QuadraticSupply

/-!
# A second moment obstruction to simulating a rare cell

A candidate simulator must match the probability of seeing the
cell at least once. A bounded second moment of the input likelihood
ratio prevents this probability from being negligible in just
one of two populations.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {Θ A B : Type*} [Fintype A] [Fintype B] {K : Channel Θ A ℝ}
    {L : Channel Θ B ℝ} {M N : ℕ → ℕ} {m n : ℕ} {c : ℝ}

namespace Rare

def secondMoment (P Q : ProbDist A ℝ) := ∑ i, P i ^ 2 / Q i

theorem secondMoment_iid (P Q : ProbDist A ℝ) (m : ℕ) :
    secondMoment (P.iid m) (Q.iid m) = secondMoment P Q ^ m := by
  have he := Fintype.prod_sum (fun _ : Fin m => fun i => P i ^ 2 / Q i)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  unfold secondMoment
  rw [he]
  simp only [iid_apply, Finset.prod_div_distrib, Finset.prod_pow]

theorem test_supported (P Q : ProbDist A ℝ) (hq : ∀ i, Q i = 0 → P i = 0)
    (g : A → ℝ) (hg : ∀ i, g i ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    2*s*P.expect g ≤ secondMoment P Q + s^2*Q.expect g := by
  rw [expect,expect,Finset.mul_sum,Finset.mul_sum,secondMoment,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (Q.nonneg i).eq_or_lt with hi|hi
  · simp [hq i hi.symm, ← hi]
  rw [← sub_le_iff_le_add,le_div_iff₀ hi]
  linarith only [sq_nonneg (P i - s*Q i*g i),
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hg i).1 (hg i).2)
      (sq_nonneg (s*Q i))]

theorem test_secondMoment (P Q : ProbDist A ℝ) (hq : ∀ i, 0 < Q i)
    (g : A → ℝ) (hg : ∀ i, g i ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    2*s*P.expect g ≤ secondMoment P Q + s^2*Q.expect g :=
  test_supported P Q (fun i h => False.elim ((hq i).ne' h)) g hg s

theorem secondMoment_bound (P Q : ProbDist A ℝ) (hn : 0 < n)
    (hm : (m : ℝ) ≤ c * (n : ℝ) ^ 2) (hp : secondMoment P Q ≤ 1 + 1 / (n : ℝ) ^ 2) :
    secondMoment (P.iid m) (Q.iid m) ≤ exp c := by
  have hh : 0 ≤ secondMoment P Q :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (Q.nonneg _)
  rw [secondMoment_iid]
  have hu : 1 + 1 / (n : ℝ) ^ 2 ≤ exp (1 / (n : ℝ) ^ 2) := by
    rw [add_comm]
    exact add_one_le_exp _
  refine (pow_le_pow_left₀ hh (hp.trans hu) m).trans ?_
  rw [← exp_nat_mul, exp_le_exp, ← mul_div_assoc, mul_one]
  exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ 2)).mpr hm

/-- Near one population the requested count has mean 1 / 4. In the
other it has mean at most the tolerance. -/
theorem moment_obstruction (b : B) (x y : Θ) (hc : 0 ≤ c)
    (hx : n * L x b = 1 / 4) (hy : n * L y b ≤ 1 / (256 * exp c))
    (hq : ∀ i, K y i = 0 → K x i = 0)
    (hp : secondMoment ((K x).iid m) ((K y).iid m) ≤ exp c)
    (h : (K.iid m).Simulates (L.iid n) (1 / (256 * exp c))) : False := by
  obtain ⟨g,hg,he⟩ := test h b
  have hu := (abs_le.mp (he x)).2
  have hl := (abs_le.mp (he y)).1
  have hx' := (seen_bound n ⟨(L x).nonneg b,(L x).le_one b⟩).2
  rw [hx] at hx'
  have hy' := (seen_bound n ⟨(L y).nonneg b,(L y).le_one b⟩).1
  have h1 : 1 ≤ exp c := one_le_exp_iff.mpr hc
  have h2 : 1 / (256 * exp c) ≤ 1 / 256 := by
    rw [div_le_iff₀ (by positivity : 0 < 256 * exp c)]
    linarith only [h1]
  have hxg : 1 / 8 ≤ ((K x).iid m).expect g := by linarith only [hu,hx',h2]
  have hyg : ((K y).iid m).expect g ≤ 2 / (256 * exp c) := by
    rw [show 2 / (256 * exp c) = 1 / (256 * exp c) + 1 / (256 * exp c) by ring]
    linarith only [hy,hy',hl]
  have hw (w : Fin m → A) (hz : (K y).iid m w = 0) : (K x).iid m w = 0 := by
    rw [iid_apply, Finset.prod_eq_zero_iff] at hz
    obtain ⟨i,hi,he⟩ := hz
    rw [iid_apply]
    exact Finset.prod_eq_zero hi (hq _ he)
  have ht := test_supported ((K x).iid m) ((K y).iid m) hw g hg (8 * exp c)
  have hs := mul_le_mul_of_nonneg_left hyg (sq_nonneg (8 * exp c))
  rw [show (8 * exp c)^2 * (2 / (256 * exp c)) = exp c / 2 by field_simp; ring] at hs
  linarith only [ht,hs,h1,hp,
    mul_le_mul_of_nonneg_left hxg (exp_pos c).le]

theorem quadratic_test (b : B) (x y : Θ) (hc : 0 ≤ c) (hn : 0 < n)
    (hx : n * L x b = 1 / 4) (hy : n * L y b ≤ 1 / (256 * exp c))
    (hq : ∀ i, 0 < K y i) (hp : secondMoment (K x) (K y) ≤ 1 + 1 / (n : ℝ) ^ 2)
    (h : (K.iid m).Simulates (L.iid n) (1 / (256 * exp c))) : c * (n : ℝ) ^ 2 < m := by
  by_contra! hm
  exact moment_obstruction b x y hc hx hy (fun i hi => False.elim ((hq i).ne' hi))
    (secondMoment_bound _ _ hn hm hp) h

end Rare

theorem Vanishing.superquadratic (h : Vanishing K L M N) (hn : Tendsto N atTop atTop)
    (b : B) (hp : ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ∃ x y, n * L x b = 1 / 4 ∧ n * L y b ≤ ε ∧ (∀ i, 0 < K y i) ∧
        Rare.secondMoment (K x) (K y) ≤ 1 + 1 / (n : ℝ) ^ 2) : Superquadratic M N := by
  rw [superquadratic_iff hn]
  intro c hc
  filter_upwards [hn.eventually (eventually_gt_atTop 0),h (1 / (256 * exp c)) (by positivity)]
    with i hi he
  have hu : 1 / (256 * exp c) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < 256 * exp c)]
    linarith only [one_le_exp_iff.mpr hc]
  obtain ⟨x,y,hx,hy,hq,hs⟩ := hp (N i) hi _ (by positivity) hu
  exact Rare.quadratic_test b x y hc hi hx hy hq hs he

end Rati.Learning.SampleConversion
