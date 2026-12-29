/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityAdaptiveJoin
import Rati.Condensation.ParityFittedMean

/-!
# A uniform bound on the cost of fitting to the count

If adding m copies of binary entropy gives a supporting
line at the true noise then the whole word pays at most
m extra nats on average. There is no lower cutoff on np.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Fitted Universal CountSimulation Masks.Frozen

variable {n : ℕ} {c : ℝ} (x : Noise)

theorem fitted_mean (hn : 0 < n) {m d : ℝ} (hm : 0 ≤ m) (f : ℝ → ℝ)
    (line : ∀ u ∈ Icc (0 : ℝ) 1, f u + m * binEntropy u ≤
      f x.p + m * binEntropy x.p + (u - x.p) * d) :
    ((square x).iid n).p.expect (fun w => n * f (frequency w)) ≤ n * f x.p + m := by
  have hp : x.p ∈ Ioo (0 : ℝ) 1 := ⟨x.pos,by linarith only [x.small]⟩
  have cost (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : f u ≤
      f x.p + (u-x.p)*(d + m*Shell.slope x.p) + m*((u-x.p)^2/(x.p*(1-x.p))) := by
    have v := Shell.level_bound hp hu
    rw [Fitted.level_eq hu,Fitted.level_eq (Ioo_subset_Icc_self hp)] at v
    linarith only [line u hu,mul_le_mul_of_nonneg_left v hm]
  have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := x.pos
  have o := sub_pos.mpr hp.2
  have bound (w : Input n) : n * f (frequency w) ≤ n * f x.p +
      (count (pattern w)-n*x.p)*(d + m*Shell.slope x.p) +
      (count (pattern w)-n*x.p)^2 * (m/(n*coinVar x.p)) := by
    refine (mul_le_mul_of_nonneg_left (cost _ (frequency_mem w)) pos.le).trans_eq ?_
    rw [← by_count w hn,coinVar]
    field_simp
  have hv := count_variance (disagreements x) n
  rw [yes] at hv
  have v : ((square x).iid n).p.expect (fun w => (count (pattern w)-n*x.p)^2) =
      n*coinVar x.p := (pattern_expect x (fun v => (count v-n*x.p)^2)).trans hv
  refine (expect_mono _ bound).trans_eq ?_
  rw [expect_add,expect_add,expect_const,expect_mul_const,expect_sub,expect_const,expected,
    sub_self,zero_mul,add_zero,expect_mul_const,v,coinVar,mul_div_cancel₀ _ (by positivity)]

theorem average (hn : 0 < n) (hc : c ∈ Ioc (1 / 2 : ℝ) 1) :
    ((square x).iid n).p.expect (fun w => n * curve c (frequency w)) ≤
      n * curve c x.p + 2 :=
  fitted_mean x hn (d:=line c x.p) (by norm_num) (curve c)
    (fun _ h => support hc ⟨x.pos,x.small.le⟩ h)

end Rati.Condensation.NoisyParity.Words.Adaptive
