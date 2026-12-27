/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerMix

/-!
# A finite sequence of fair choices with a geometric cost bound

With probability one half, publish a row from a sampled table.
Otherwise continue with the corrected remainder. At the last stage
use the full list. No infinite alphabet or limiting encoder is needed.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {U C I B x R : ℝ}
    {a b f : (Fin n → F) → (Fin n → E) → ℝ}
    {v u : Book F n}

theorem combine_stages (p : Regular w P μ I B C) (s : Scale n r x)
    (w' : Full w v) (d : ∀ i, Valid w t r (v.get i))
    {L J : ℝ} (l : 0 ≤ L) (m : 0 ≤ J)
    (g : ∀ U, 1 ≤ U → stageCost (Fintype.card E) n r C U (threshold n I B C x U)
      ≤ L + J * log U)
    (h : 1 ≤ U) (j : ∀ i, Remainder (P ∘ i) r U (a i)) (k : ℕ) :
    ∃ z, Represents w P t r (total v (accepted P a)) z ∧
      z.cost ≤ L + J * (log U + log 4) + 2 * log 2 + log v.size / 2 ^ k := by
  induction k generalizing U a with
  | zero =>
    have w'' (i y) : 0 ≤ a i y :=
      le_trans (by norm_num) ((allowance_spec h).2.2.1.trans ((j i).mem y).1)
    obtain ⟨z,r',b⟩ := from_book (P := P) (u := v) d w'' fun i => (j i).moments
    refine ⟨z,r',b.trans ?_⟩
    rw [pow_zero,div_one]
    exact le_add_of_nonneg_left (add_nonneg (add_nonneg l (mul_nonneg m
      (add_nonneg (log_nonneg h) (log_nonneg (by norm_num)))))
      (mul_nonneg zero_le_two (log_nonneg (by norm_num))))
  | succ k ih =>
    obtain ⟨z,b,q,y,f,e,o⟩ := halve p s h w' d j
    obtain ⟨z',y',f'⟩ := ih (by linarith only [h] : 1 ≤ 4*U) e
    obtain ⟨d',u,c⟩ := y.mix y' o
    refine ⟨d',u,c.trans ?_⟩
    rw [log_mul (by norm_num : (4:ℝ) ≠ 0) (zero_lt_one.trans_le h).ne'] at f'
    rw [pow_succ,← div_div]
    linarith only [f.trans (g U h),f']

theorem Regular.layered (p : Regular w P μ I B C) (s : Scale n r x) (t : F → D)
    {L J : ℝ} (l : 0 ≤ L) (m : 0 ≤ J)
    (g : ∀ U, 1 ≤ U → stageCost (Fintype.card E) n r C U (threshold n I B C x U)
      ≤ L + J * log U) :
    ∃ z : Draw (Layer F E n), Design w P μ t r z ∧
      z.cost ≤ L + J * log 4 + 2 * log 2 + 1 := by
  obtain ⟨v,_,d,y⟩ := tables (n := n) w t r
  have e : Full w v := y
  obtain ⟨k,h⟩ := exists_nat_gt (log v.size)
  have a : log v.size / 2 ^ k ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact h.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
  obtain ⟨z,l',c⟩ := combine_stages p s e d l m g le_rfl
    (a := fun _ _ => 1) (fun i => Remainder.one _ _) k
  have b : total v (accepted P (fun _ _ => 1)) = (μ.iid n).p.prob := by
    have u : accepted P (n := n) (fun _ _ => 1) = block P := by
      funext f r
      simp only [accepted,mul_one]
    rw [u]
    exact funext (e.base p.mean)
  rw [b] at l'
  rw [log_one,zero_add] at c
  exact ⟨z,l'.finish,c.trans (add_le_add le_rfl a)⟩

end Rati.Condensation.Law.Marginal
