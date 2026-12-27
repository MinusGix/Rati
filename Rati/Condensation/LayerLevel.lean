/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerBalance
import Rati.Condensation.DesignCost
import Rati.Condensation.ViewScale

/-!
# A likelihood cutoff for one stage

For a fixed stage the extra log likelihood is a constant times
the square root of the product of length and inspection size.
Multiplying the density ceiling by four increases this constant
by a fixed amount.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r : ℕ} {x U C : ℝ}

def level (C U : ℝ) := 2 + log (spreadFactor C) + log 16 + 2 * log U

theorem level_two (c : 1 ≤ C) (h : 1 ≤ U) : 2 ≤ level C U := by
  unfold level
  linarith only [log_nonneg (spreadFactor_one (zero_le_one.trans c)),log_nonneg h,
    log_nonneg (show (1:ℝ) ≤ 16 by norm_num)]

theorem tolerance_pos (h : 1 ≤ U) : 0 < tolerance U :=
  div_pos (allowance_spec h).1 (mul_pos zero_lt_two (zero_lt_one.trans_le h))

theorem tolerance_log (h : 1 ≤ U) : log (tolerance U) = -(log 16 + 2 * log U) := by
  have y := zero_lt_one.trans_le h
  have b : tolerance U = 1 / (16 * U ^ 2) := by
    unfold tolerance allowance
    field_simp
    ring
  rw [b,one_div,log_inv,log_mul (by norm_num) (by positivity),log_pow]
  norm_num

theorem stage_tail (d : Scale n r x) (c : 1 ≤ C) (h : 1 ≤ U) :
    exp (-(n * (level C U * √x) ^ 2)) ≤ (tolerance U / spreadFactor C ^ r) ^ 2 := by
  have v := tolerance_pos h
  have l := zero_lt_one.trans_le (spreadFactor_one (zero_le_one.trans c))
  have m := level_two c h
  have e : 2 * level C U ≤ level C U ^ 2 := by nlinarith only [m]
  have g := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg r)
  have a : 0 ≤ 2 + log 16 + 2 * log U := by
    linarith only [log_nonneg (show (1:ℝ) ≤ 16 by norm_num),log_nonneg h]
  apply (log_le_log_iff (exp_pos _) (by positivity)).mp
  rw [log_exp,mul_pow,sq_sqrt d.mem.1.le,mul_left_comm (n:ℝ),d.ratio,log_pow,
    log_div v.ne' (pow_pos l _).ne',log_pow,tolerance_log h,Nat.cast_ofNat]
  unfold level at g ⊢
  linarith only [g,le_mul_of_one_le_left a d.one_r]

def threshold (n : ℕ) (I B C x U : ℝ) :=
  exp (n * (I + deviation B (level C U * √x)))

variable {E : Type} [Fintype E] {p : Fin n → Law E} {μ : Law E}
    {I B : ℝ} {a : (Fin n → E) → ℝ}

structure Portion (μ : Law E) (p : Fin n → Law E) (r : ℕ) (U R : ℝ)
    (a b : (Fin n → E) → ℝ) : Prop where
  mem : ∀ y, b y ∈ Icc 0 (a y + allowance U)
  cap : ∀ y, (tensor p).p y * b y ≤ (2 * U) * (R * (μ.iid n).p y)
  moments : Agree r (fun y => (tensor p).p y * b y) (tensor p).p.prob

theorem Remainder.portion (q : Remainder p r U a) (d : Scale n r x) (h : 1 ≤ U)
    (c : 1 ≤ C) (l : ∀ i y, 1 ≤ C * (p i).p y) (m : ∀ i, klDiv (p i).p μ.p = I)
    (b : ∀ i y, |log ((p i).p y / μ.p y) - I| ≤ B) :
    ∃ v, Portion μ p r U (threshold n I B C x U) a v := by
  let t := level C U * √x
  let R := threshold n I B C x U
  let bad := fun y => if R * (μ.iid n).p y < (tensor p).p y then (1 : ℝ) else 0
  have g (y) : bad y ∈ Icc 0 1 := by unfold bad; split <;> simp
  have m' : 0 ≤ t := mul_nonneg (zero_le_two.trans (level_two c h)) (sqrt_nonneg _)
  have k := likelihood_tail m' m b
  obtain ⟨v,j',w⟩ := q.adjust h (zero_le_one.trans c) l g (k.trans (stage_tail d c h))
  have y (z) : v z ∈ Icc 0 (a z + allowance U) := by
    have l' := (allowance_spec h).1
    have p' := (allowance_spec h).2.2.1.trans (q.mem z).1
    exact ⟨(j' z).1,(j' z).2.trans (mul_le_of_le_one_right
      (by linarith only [l',p']) (sub_le_self _ (g z).1))⟩
  refine ⟨v,y,fun z => ?_,w⟩
  have v' := (j' z).2
  unfold bad at v'
  split at v' <;> rename_i e
  · rw [sub_self,mul_zero] at v'
    exact (mul_nonpos_of_nonneg_of_nonpos ((tensor p).p.nonneg _) v').trans
      (mul_nonneg (by linarith only [h]) (mul_nonneg (exp_pos _).le ((μ.iid n).p.nonneg z)))
  rw [mul_comm]
  exact mul_le_mul (by linarith only [(y z).2,(q.mem z).2,(allowance_spec h).2.1,h])
    (le_of_not_gt e) ((tensor p).p.nonneg _) (by linarith only [h])

end Rati.Condensation.Law.Marginal
