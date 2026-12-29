/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramArchive
import Rati.Condensation.ShellLayer

/-!
# An elementary lower bound for the entropy of a fair count

The maximum point probability is at most one over the square
root of the number of possible counts. Only the recursion for
two consecutive middle binomial coefficients is needed.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

private theorem even_peak (m : ℕ) :
    (2*m + 1 : ℝ) * ((Nat.choose (2*m) m : ℝ) / 2^(2*m))^2 ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have a := congrArg (fun k : ℕ => (k : ℝ)) (Nat.add_one_mul_choose_eq (2*m) m)
    rw [Nat.choose_symm_half] at a
    have b : Nat.choose (2*(m+1)) (m+1) = 2 * Nat.choose (2*m+1) m := by
      rw [show 2*(m+1) = 2*m+1+1 by omega,Nat.choose_succ_succ,Nat.choose_symm_half,← two_mul]
    push_cast at a
    let y := (Nat.choose (2*m) m : ℝ) / 2^(2*m)
    have u : (Nat.choose (2*(m+1)) (m+1) : ℝ) / 2^(2*(m+1)) =
        ((2*m+1) * y) / (2*(m+1)) := by
      rw [b,show 2*(m+1) = 2*m+2 by omega,pow_add]
      push_cast
      unfold y
      field_simp
      linarith only [a]
    rw [u,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    push_cast
    change (2*m+1 : ℝ) * y^2 ≤ 1 at ih
    have z := mul_le_mul_of_nonneg_left ih (sq_nonneg (2*(m+1:ℝ)))
    nlinarith only [z,mul_nonneg (by positivity : (0:ℝ) ≤ 2*m+1) (sq_nonneg y)]

theorem peak (n k : ℕ) :
    (n + 1 : ℝ) * ((Nat.choose n k : ℝ) / 2^n)^2 ≤ 1 := by
  have step : (Nat.choose n k : ℝ) / 2^n ≤ (Nat.choose n (n/2) : ℝ) / 2^n :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_middle k n)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step 2)
    (by positivity : (0:ℝ) ≤ n+1)).trans ?_
  rcases Nat.even_or_odd n with ⟨m,e⟩|⟨m,e⟩
  · rw [e,← two_mul,show 2*m/2 = m by omega,Nat.cast_mul,Nat.cast_ofNat]
    exact even_peak m
  rw [e,show (2*m+1)/2 = m by omega]
  have b : (Nat.choose (2*m+1) m : ℝ) / 2^(2*m+1) =
      (Nat.choose (2*(m+1)) (m+1) : ℝ) / 2^(2*(m+1)) := by
    rw [show 2*(m+1) = 2*m+1+1 by omega,Nat.choose_succ_succ,Nat.choose_symm_half,
      pow_succ _ (2*m+1)]
    push_cast
    ring
  rw [b]
  refine le_trans ?_ (even_peak (m+1))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  push_cast
  linarith

/-- The number of true letters. -/
def total {n : ℕ} (w : Sample Bool n) := counts n w true

theorem fair_lower (μ : Law Bool) (f : ∀ b, μ.p b = 1 / 2) (n : ℕ) :
    log (n+1:ℝ) / 2 ≤ (μ.iid n).H total := by
  have g (w : Sample Bool n) : (μ.iid n).mass total (total w) =
      (Nat.choose n (total w).val : ℝ) / 2^n := by
    have t := Shell.hit_mean (n:=n) f (total w).val Finset.univ
    rw [Finset.card_univ,Fintype.card_fin] at t
    refine Eq.trans ?_ t
    apply Finset.sum_congr rfl
    intro v _
    have h : Shell.count Finset.univ v = (total w).val ↔ total v = total w := by
      have u : Shell.count Finset.univ v = (total v).val := by
        simp only [Shell.count,total,counts]
        refine congrArg (Finset.card (α:= Fin n)) ?_
        ext i
        simp
      rw [u,Fin.ext_iff]
    unfold Shell.hit
    by_cases e : total v = total w
    · rw [ite_eq_left e,ite_eq_left (h.mpr e),mul_one]
    rw [ite_eq_right e,ite_eq_right (mt h.mp e),mul_zero]
  have point (w : Sample Bool n) :
      log (n+1:ℝ) / 2 ≤ -log ((μ.iid n).mass total (total w)) := by
    have p := (μ.iid n).mass_pos total w
    have h := peak n (total w).val
    rw [← g w] at h
    have k := log_nonpos (by positivity) h
    rw [log_mul (by positivity) (by positivity),log_pow] at k
    norm_num at k
    linarith
  exact (expect_const (μ.iid n).p _).symm.trans_le ((μ.iid n).p.expect_mono point)

end Rati.Condensation.TwoReader.Histogram
