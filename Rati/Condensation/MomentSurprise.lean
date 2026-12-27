/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentTilt
import Rati.Condensation.ViewScale

/-!
# How much conditioning can move a locally independent law

Changing a fixed fraction of the mean of an additive test costs
order r log(en/r) in surprise. This bound uses only joint laws
on at most r positions.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E : Type} [Fintype E] {n r k : ℕ}
    {P Q : ProbDist (Fin n → E) ℝ} {f : Fin n → E → ℝ} {α t ε : ℝ}
variable {G : Type} [Fintype G] {ρ : Law G} {y : G → Fin n → E}

theorem modulus_mem (a : t ∈ Ioc (0 : ℝ) 1) : modulus t ∈ Ioc (0 : ℝ) 1 := by
  have v := mul_nonpos_of_nonneg_of_nonpos a.1.le (log_nonpos a.1.le a.2)
  have b := log_le_sub_one_of_pos (inv_pos.mpr a.1)
  rw [log_inv] at b
  unfold modulus
  constructor
  · linarith only [v,a.1]
  linarith only [mul_le_mul_of_nonneg_left b a.1.le,mul_inv_cancel₀ a.1.ne']

def tiltFee (ε : ℝ) := 13 - 4 * log ε

theorem tiltFee_pos (d : ε ∈ Ioc (0 : ℝ) 1) : 0 < tiltFee ε := by
  unfold tiltFee
  linarith only [log_nonpos d.1.le d.2]

private theorem surprise (a : t ∈ Ioc (0 : ℝ) 1) (w : n * t = r) (j : 2 ≤ r)
    (z : Agree r P.prob ((ρ.iid n).mass (fun v i => y (v i) i)))
    (g : ∀ x, α * Q x ≤ P x) (u : 0 < α)
    (h : ∀ i, ρ.p.expect (fun w => f i (y w i)) = 0) (b : ∀ i x, |f i x| ≤ 1)
    (d : ε ∈ Ioc (0 : ℝ) 1) (high : n * ε ≤ Q.expect (linearScore f)) :
    n * modulus t ≤ 4 * (-log α) + tiltFee ε * r := by
  let k := 2 * (r / 2)
  have m : Even k := ⟨r/2,two_mul _⟩
  have l : k ≤ r := by unfold k; omega
  have c : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have v := zero_lt_one.trans_le c
  have e := sqrt_pos.mpr a.1
  have r' : (r:ℝ) ≤ 2 * k := by exact_mod_cast (show r ≤ 2 * k by unfold k; omega)
  have q : ε / √t ≤ √t / r * Q.expect (linearScore f) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left high (div_pos e v).le)
    apply le_of_mul_le_mul_left _ v
    rw [← mul_assoc,mul_div_cancel₀ _ v.ne',← w]
    apply le_of_mul_le_mul_right _ e
    rw [mul_assoc,div_mul_cancel₀ _ e.ne']
    exact le_of_eq (by rw [mul_comm (√t),mul_assoc _ (√t),mul_self_sqrt a.1.le]; ring)
  have k' := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos d.1 e).le q k) u.le).trans
    (tilt_moment z g u v h b m l e.le)
  rw [sq_sqrt a.1.le,mul_left_comm (n:ℝ),w] at k'
  have b' := log_le_log (mul_pos u (pow_pos (div_pos d.1 e) k)) k'
  rw [log_mul u.ne' (pow_pos (div_pos d.1 e) k).ne',log_pow,log_div d.1.ne' e.ne',
    log_sqrt a.1.le,log_mul (by norm_num) (exp_pos _).ne',log_exp] at b'
  rw [modulus,mul_sub,← mul_assoc,w,tiltFee]
  linarith only [b',mul_le_mul_of_nonpos_right r' (log_nonpos a.1.le a.2),
    mul_le_mul_of_nonpos_right (Nat.cast_le.mpr l) (log_nonpos d.1.le d.2),
    log_le_sub_one_of_pos zero_lt_two,c]

theorem tilt_mean (a : t ∈ Ioc (0 : ℝ) 1) (w : n * t = r) (j : 2 ≤ r)
    (z : Agree r P.prob ((ρ.iid n).mass (fun v i => y (v i) i)))
    (g : ∀ x, α * Q x ≤ P x) (u : α ∈ Ioc (0 : ℝ) 1)
    (h : ∀ i, ρ.p.expect (fun w => f i (y w i)) = 0) (b : ∀ i x, |f i x| ≤ 1)
    (d : ε ∈ Ioc (0 : ℝ) 1) :
    modulus t * Q.expect (linearScore f) ≤
      modulus t * (n * ε) + (4 * (-log α) + tiltFee ε * r) := by
  have m := (modulus_mem a).1
  rcases le_total (Q.expect (linearScore f)) (n * ε) with y|y
  · have e := neg_nonneg.mpr (log_nonpos u.1.le u.2)
    have k := tiltFee_pos d
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left y m.le) (by positivity)
  have l : Q.expect (linearScore f) ≤ n := by
    refine le_trans (Q.expect_mono (g := fun _ => ∑ _ : Fin n, (1:ℝ)) fun x => ?_) ?_
    · exact Finset.sum_le_sum fun i _ => (abs_le.mp (b i (x i))).2
    simp [ProbDist.expect_const]
  refine le_add_of_nonneg_of_le (mul_nonneg m.le (mul_nonneg (Nat.cast_nonneg n) d.1.le)) ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right l m.le).trans (surprise a w j z g u.1 h b d y)

end Rati.Condensation.Law.Marginal
