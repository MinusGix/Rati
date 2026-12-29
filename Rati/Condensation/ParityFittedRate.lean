/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedError
import Rati.Condensation.ParityArchiveCover

/-!
# The total price and loss of the fitted forecasts on one word
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open CountSimulation Universal

def crossEntropy (u q : ℝ) := -(1-u)*log (1-q) - u*log q

def price (u t : ℝ) := log 2 + crossEntropy u (cap u) - 2*binEntropy t

variable {n : ℕ} {u t : ℝ} (w : Input n)

def frequency := count (pattern w) / n

theorem frequency_mem : frequency w ∈ Icc (0 : ℝ) 1 := by
  have h : count (pattern w) ≤ n := by
    rw [count_eq]
    exact_mod_cast count_le w
  unfold frequency
  constructor
  · rw [count_eq]
    positivity
  exact div_le_one_of_le₀ h (by positivity)

theorem by_count (hn : 0 < n) : n * frequency w = count (pattern w) :=
  mul_div_cancel₀ _ (Nat.cast_pos.mpr hn : 0 < (n:ℝ)).ne'

theorem frequency_eq {v : Input n} (h : key w = key v) : frequency w = frequency v := by
  unfold frequency
  rw [count_eq,count_eq,show ones (pattern w) = ones (pattern v) from congrArg Fin.val h]

theorem pair_sum (h : (n : ℝ) * u = count (pattern w)) (a b : ℝ) :
    ∑ j, atPair (w j) a b = n*((1-u)*a + u*b) := by
  have eq (j : Fin n) : atPair (w j) a b = a + hit (pattern w j) * (b-a) := by
    unfold atPair pattern
    rcases hw : w j with ⟨x,y⟩
    cases x <;> cases y <;> simp [hit]
  simp_rw [eq]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← count,← h]
  ring

namespace Fit

variable (g : Fit u t)

theorem loss_word (h : (n : ℝ) * u = count (pattern w)) (i : Bool) :
    (∑ j, (g.row (w j)).p.expect (bitLoss i (w j))) = n*t := by
  simp_rw [error]
  rw [pair_sum w h,weighted]

theorem prior_word (h : (n : ℝ) * u = count (pattern w)) (hq : cap u ∈ Ioo (0 : ℝ) 1) :
    (∑ j, -log (Distortion.prior (cap u) (w j))) =
      n * (log 2 + crossEntropy u (cap u)) := by
  have eq (j : Fin n) : -log (Distortion.prior (cap u) (w j)) =
      atPair (w j) (log 2 - log (1-cap u)) (log 2 - log (cap u)) := by
    unfold atPair Distortion.prior
    split
    · rw [log_div (sub_pos.mpr hq.2).ne' two_ne_zero]; ring
    rw [log_div hq.1.ne' two_ne_zero]; ring
  simp_rw [eq]
  rw [pair_sum w h,crossEntropy]
  ring

theorem price_word (h : (n : ℝ) * u = count (pattern w)) :
    (∑ j, klDiv (g.row (w j)).p g.guess.p) = n * price u t := by
  simp_rw [charge]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_add_distrib,
    pair_sum w h,weighted,prior_word w h g.hq,price,binEntropy,log_inv,log_inv]
  ring

end Fit

end Rati.Condensation.NoisyParity.Words.Fitted
