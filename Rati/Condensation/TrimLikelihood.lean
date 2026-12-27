/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductTail
import Rati.Condensation.BalancedTrim

/-!
# A likelihood cap compatible with exact small marginals

Discard the upper tail of the information density, then reduce
some further weights so every local test has the original mean.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r : ℕ} {E : Type} [Fintype E] {p : Fin n → Law E} {μ : Law E}
    {B C I η : ℝ}

def tilt (r n : ℕ) (C η : ℝ) := √(log (2 * degreeCost r n C / η) / n)

theorem tilt_tail [NeZero n] (c : 0 ≤ C) (e : η ∈ Ioc (0 : ℝ) (1 / 2)) :
    exp (-(n * tilt r n C η ^ 2)) * degreeCost r n C ≤ η / 2 := by
  have a : 1 ≤ degreeCost r n C := degree_one c
  have b : 1 ≤ 2 * degreeCost r n C / η :=
    (le_div_iff₀ e.1).mpr (by linarith only [a,e.2])
  have x : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [tilt,sq_sqrt (div_nonneg (log_nonneg b) x.le),mul_div_cancel₀ _ x.ne',exp_neg,
    exp_log (zero_lt_one.trans_le b),inv_div,div_mul_eq_mul_div]
  exact (div_le_div_iff₀ (by linarith : 0 < 2 * degreeCost r n C) two_pos).mpr (by linarith)

structure Trim (μ : Law E) (r : ℕ) (η R : ℝ) (p : Fin n → Law E)
    (a : (Fin n → E) → ℝ) : Prop where
  mem : ∀ x, a x ∈ Icc 0 (1 - η / 2)
  cap : ∀ x, (tensor p).p x * a x ≤ R * (μ.iid n).p x
  moments : Agree r (fun x => (tensor p).p x * a x) (fun x => (1 - η) * (tensor p).p x)

theorem likelihood_tail {t : ℝ} (e : 0 ≤ t)
    (m : ∀ i, klDiv (p i).p μ.p = I)
    (b : ∀ i x, |log ((p i).p x / μ.p x) - I| ≤ B) :
    let R := exp (n * (I + deviation B t))
    let bad := fun x => if R * (μ.iid n).p x < (tensor p).p x then (1 : ℝ) else 0
    (tensor p).p.expect bad ≤ exp (-(n * t ^ 2)) := by
  intro R bad
  let f := fun (i : Fin n) x => log ((p i).p x / μ.p x) - I
  have a (i) : (p i).p.expect (f i) = 0 := by
    unfold f
    rw [ProbDist.expect_sub,ProbDist.expect_const,sub_eq_zero]
    exact m i
  have u (x) (v : 0 < bad x) : n * deviation B t ≤ ∑ i, f i (x i) := by
    have w : R < (tensor p).p x / (μ.iid n).p x := by
      rw [lt_div_iff₀ ((μ.iid n).pos _)]
      unfold bad at v
      split at v <;> first | assumption | exact (lt_irrefl _ v).elim
    have k := log_lt_log (exp_pos _) w
    rw [log_exp,tensor_apply,iid_apply,← Finset.prod_div_distrib,
      log_prod (fun i _ => (div_pos ((p i).pos _) (μ.pos _)).ne')] at k
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    linarith only [k]
  exact tail p f a b e bad (fun x => by unfold bad; split <;> simp) u

theorem trim_likelihood [NeZero n] (r : ℕ)
    (e : η ∈ Ioc (0 : ℝ) (1 / 2)) (c : 0 ≤ C) (l : ∀ i x, 1 ≤ C * (p i).p x)
    (m : ∀ i, klDiv (p i).p μ.p = I)
    (b : ∀ i x, |log ((p i).p x / μ.p x) - I| ≤ B) :
    ∃ a, Trim μ r η (exp (n * (I + deviation B (tilt r n C η)))) p a := by
  let t := tilt r n C η
  let R := exp (n * (I + deviation B t))
  let bad := fun x => if R * (μ.iid n).p x < (tensor p).p x then (1 : ℝ) else 0
  have d (x) : bad x ∈ Icc 0 1 := by unfold bad; split <;> simp
  have k := likelihood_tail (show 0 ≤ t from sqrt_nonneg _) m b
  have z : 0 ≤ degreeCost r n C := zero_le_one.trans (degree_one c)
  obtain ⟨v,h,q⟩ := balanced c l e d
    ((mul_le_mul_of_nonneg_right k z).trans (tilt_tail c e))
  refine ⟨v,fun x => ⟨(h x).1,(h x).2.trans (mul_le_of_le_one_right
    (by linarith only [e.2]) (sub_le_self _ (d x).1))⟩,fun x => ?_,q⟩
  have l' := (h x).2
  unfold bad at l'
  split at l' <;> rename_i g
  · rw [sub_self,mul_zero] at l'
    exact (mul_nonpos_of_nonneg_of_nonpos ((tensor p).p.nonneg _) l').trans
      (mul_nonneg (exp_pos _).le ((μ.iid n).p.nonneg _))
  exact (mul_le_of_le_one_right ((tensor p).p.nonneg _)
    (by linarith only [l',e.1])).trans (le_of_not_gt g)

end Rati.Condensation.Law.Marginal
