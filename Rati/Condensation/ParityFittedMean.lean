/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedAllowance
import Rati.Condensation.ParityArchiveMean

/-!
# Fitting the noise adds at most one nat to the average trial price
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open CountSimulation Universal Masks.Frozen

variable {n : ℕ} {c : ℝ} (x : Noise)

def scale (n : ℕ) (p c : ℝ) := 2*c/(n*p*(1-c*p))

def trialCost (c : ℝ) (w : Input n) := n * price (frequency w) (c * frequency w)

theorem cost_bound (hn : 0 < n) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) (w : Input n) :
    trialCost c w ≤ n * base x.p c + (count (pattern w)-n*x.p)*tangent x.p c +
      (count (pattern w)-n*x.p)^2 * scale n x.p c := by
  have hp := x.pos
  have hs := hc.1
  have hv : 0 < 1-c*x.p := by nlinarith only [hc.1,hc.2,x.small]
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_left (price_bound x hc (frequency_mem w)) nn.le).trans_eq ?_
  rw [← by_count w hn,scale]
  field_simp

theorem quadratic (hn : 0 < n) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    n * coinVar x.p * scale n x.p c ≤ 1 := by
  have hp := x.pos
  have hs := hc.1
  have hv : 0 < 1-c*x.p := by nlinarith only [hc.1,hc.2,x.small]
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [scale,coinVar]
  field_simp
  rw [mul_comm x.p c,div_le_iff₀ hv]
  linarith only [hc.2,mul_pos hs hp]

theorem average (hn : 0 < n) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    ((square x).iid n).p.expect (trialCost c) ≤ n * base x.p c + 1 := by
  have hv := count_variance (disagreements x) n
  rw [yes] at hv
  have v : ((square x).iid n).p.expect (fun w => (count (pattern w)-n*x.p)^2) =
      n*coinVar x.p := (pattern_expect x (fun v => (count v-n*x.p)^2)).trans hv
  refine (expect_mono _ (cost_bound x hn hc)).trans ?_
  rw [expect_add,expect_add,expect_const,expect_mul_const,expect_sub,expect_const,expected,
    sub_self,zero_mul,add_zero,expect_mul_const,v]
  exact add_le_add le_rfl (quadratic x hn hc)

end Rati.Condensation.NoisyParity.Words.Fitted
