/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOverlapCount

/-!
# Error and likelihood bounds on a selected layer

The count enforces the same lower bound on the sum of the gains
for every retained forecast. The letter identity then bounds each
reader's expected errors separately.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Overlap
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Marginal Counts

variable (p : Noise) {n : ℕ}
    {b : Fin n → Option Bool} {z : Fin n → State} {k : ℕ} {V : ℝ}

def Chosen (b : Fin n → Option Bool) (z : Fin n → State) (k : ℕ) (V : ℝ) :=
  Shell.Shift (slots b z).card k (Counts.bias p) (totalLog p b z) (n * common p) V

variable {p}

theorem Chosen.gain_le (a : Chosen p b z k V) (h : Fin n → Bool)
    (l : 0 < density b z k h) : n * common p ≤ ∑ i, gain p (b i) (z i) (h i) := by
  rw [gain_sum]
  unfold density Shell.density at l
  split at l
  · rename_i e
    rw [e]
    exact a.attain
  exact (lt_irrefl _ l).elim

theorem Chosen.cap (a : Chosen p b z k V) (h : Fin n → Bool) :
    2 * (tensor (base p ∘ b)).p z * density b z k h ∈
      Icc 0 (exp (n * common p + V) * ((square p).iid n).p z) := by
  have v := (tensor (base p ∘ b)).pos z
  have l := ((square p).iid n).pos z
  have e : totalLog p b z =
      log ((tensor (base p ∘ b)).p z) - log (((square p).iid n).p z) := by
    rw [← log_div v.ne' l.ne',tensor_apply,iid_apply,← Finset.prod_div_distrib,
      log_prod (fun i _ => (div_pos (((base p ∘ b) i).pos (z i)) ((square p).pos (z i))).ne')]
    rfl
  unfold density Shell.density
  split
  · have r := Shell.factor_pos a.range
    refine ⟨by positivity,(log_le_log_iff (by positivity) (by positivity)).mp ?_⟩
    rw [log_mul (by positivity) r.ne',log_mul two_ne_zero v.ne',
      log_mul (exp_pos _).ne' l.ne',log_exp]
    linarith only [a.cost,e]
  rw [mul_zero]
  exact ⟨le_rfl,by positivity⟩

private theorem weighted_error (a : Chosen p b z k V) (j : Bool) (h : Fin n → Bool) :
    Shell.slope (Counts.bias p) * (density b z k h * errors (read j) (wanted b h) z) ≤
      (∑ i, density b z k h * bill p j (b i) (z i) (h i)) - density b z k h * (n * common p) := by
  rw [← Finset.mul_sum,mul_left_comm,← mul_sub]
  have d : 0 ≤ density b z k h := by
    unfold density Shell.density
    split
    · exact (Shell.factor_pos a.range).le
    exact le_rfl
  rcases d.eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ e.le
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => letter_identity p j (b i) (z i) (h i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at t
  unfold errors wanted
  linarith only [t,a.gain_le h e]

theorem Chosen.loss (a : Chosen p b z k V) (j : Bool) :
    ((uniform Bool).iid n).p.expect (fun h => density b z k h * errors (read j) (wanted b h) z) ≤
      ∑ i, allowance p j (b i) (z i) := by
  let ν := (uniform Bool).iid n
  have w := ν.p.expect_mono (weighted_error a j)
  rw [ProbDist.expect_const_mul,ProbDist.expect_sub,ProbDist.expect_mul_const,
    density_mean a.range,one_mul,← ν.sum_expect] at w
  unfold ν at w
  simp_rw [density_bill p a.range] at w
  unfold allowance
  rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  exact (le_div_iff₀' (parameters p).positive).mpr w

end Rati.Condensation.NoisyParity.Words.Overlap
