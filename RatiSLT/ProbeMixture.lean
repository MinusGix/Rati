/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogTilt
import RatiSLT.ProbeBet
import RatiSLT.BinaryStop

/-! # Mixing signal shifts over a finite interval

Use a log-uniform distribution on shift magnitudes. Each alternative
uses the same plan, evaluated on the same record. At zero signal
even a masked plan has the same reference law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}

def shiftRatio (H : ProbePlan) (s c u : ℝ) : Weight :=
  fun n a => H.law (s + c * u) n a / H.law s n a

def window (H : ProbePlan) (s c l r : ℝ) : Weight :=
  fun n a => LogTilt.mean l r (fun u => H.shiftRatio s c u n a)

theorem continuous_shift (H : ProbePlan) (s c : ℝ) (a : Row n) :
    Continuous fun u => H.shiftRatio s c u n a :=
  ((continuous_likelihood (H.probes a) a).comp (show Continuous fun u : ℝ => s + c * u by
    fun_prop)).div_const (H.law s n a)

theorem shift_pos (H : ProbePlan) (s c u : ℝ) (a : Row n) :
    0 < H.shiftRatio s c u n a :=
  div_pos (H.law_pos _ _) (H.law_pos _ _)

theorem shift_fair (H : ProbePlan) (s c u : ℝ) :
    Capital (fun n a => H.law s n a) (H.shiftRatio s c u) := by
  refine ⟨fun n a => (H.shift_pos _ _ _ _).le, fun n a => ?_⟩
  simp only [shiftRatio, mul_div_cancel₀ _ (H.law_pos s _).ne']
  exact (H.coherent _).split _ _

theorem window_entry (H : ProbePlan) (s c : ℝ) (hl : 0 < l) (hr : l < r) (a : Row 0) :
    H.window s c l r 0 a = 1 := by
  simp only [window, shiftRatio, law_apply, likelihood, Finset.univ_eq_empty,
    Finset.prod_empty, div_one, LogTilt.mean_const hl hr]

theorem window_fair (H : ProbePlan) (s c : ℝ) (hl : 0 < l) (hr : l < r) :
    Capital (fun n a => H.law s n a) (H.window s c l r) := by
  refine ⟨fun n a => LogTilt.mean_nonneg hl hr (fun u => (H.shift_pos _ _ u _).le), fun n a => ?_⟩
  unfold window
  rw [← LogTilt.linear hl hr (H.continuous_shift _ _ _) (H.continuous_shift _ _ _),
    ← LogTilt.scale]
  exact congrArg (LogTilt.mean l r) (funext fun u => (H.shift_fair s c u).fair n a)

theorem window_zero (H : ProbePlan) (l r : ℝ) (a : Row n) :
    H.window 0 1 l r n a = LogTilt.mean l r (fun u => H.ratio u n a) := by
  simp only [window, shiftRatio, one_mul, zero_add, ratio]

theorem continuous_ratio (H : ProbePlan) (a : Row n) :
    Continuous fun u => H.ratio u n a :=
  (continuous_likelihood (H.probes a) a).div_const (H.law 0 n a)

theorem window_idle {a : Row n} (h : H.pick n a = 0) (l r : ℝ) :
    Inactive (H.window 0 1 l r) n a := by
  intro b
  simp only [window_zero, ratio_idle h _ b]

theorem window_capital (H J : ProbePlan) (hl : 0 < l) (hr : l < r) :
    Capital (fun n a => J.law 0 n a) (H.window 0 1 l r) := by
  simp only [null_eq J H]
  exact H.window_fair 0 1 hl hr

theorem fairTree (H : ProbePlan) : FairTree (fun n a => H.law 0 n a) := by
  refine ⟨fun _ _ => H.law_pos _ _, fun n a b => ?_⟩
  simp [law_follow, choice_zero, ProbDist.uniform_apply, div_eq_mul_inv]

theorem window_high (s : ℝ) (hc : c ^ 2 = 1) (hl : 0 < l) (hr : l < r)
    (ht : 0 < t) (hz : 0 < z) (ha : l * t ≤ z) (hb : z + 1 ≤ r * t)
    {a : Row n} (he : H.clock n a = t ^ 2) (hs : z * t ≤ c * H.residual s n a) :
    Real.exp (z ^ 2 / 2 - 1 / 2) / ((z + 1) * (Real.log r - Real.log l)) ≤
      H.window s c l r n a := by
  refine LogTilt.lower hl hr ht hz (H.continuous_shift s c a)
    (fun u => (H.shift_pos _ _ u _).le) ha hb fun u hu => ?_
  have hu' := (div_pos hz ht).le.trans hu.1
  rw [shiftRatio, le_div_iff₀ (H.law_pos _ _), mul_comm]
  refine le_trans ?_ (H.reweight_lower s (s + c * u) a)
  apply mul_le_mul_of_nonneg_left _ (H.law_pos s a).le
  have hh : H.info n a ≤ t ^ 2 := by rw [← he]; exact le_add_of_nonneg_left zero_le_two
  rw [Real.exp_le_exp, add_sub_cancel_left, mul_pow, mul_pow, hc, one_mul]
  linarith only [mul_le_mul_of_nonneg_right hs hu', mul_le_mul_of_nonneg_right hh (sq_nonneg u)]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.window_bound (hx : Follows P H s X) (c : ℝ)
    (hl : 0 < l) (hr : l < r) (hb : 0 < b) :
    P.real {ω | ∃ n, b ≤ H.window s c l r n (history X n ω)} ≤ 1 / b := by
  let E : Events := fun n a => b ≤ H.window s c l r n a
  have hp := H.coherent s
  have hw := (H.window_fair s c hl hr).weight hp
  have he := crossing_ratio (D := H.law s) (E := E) hx hp hw.superWeight hb
    (fun n a ha => mul_le_mul_of_nonneg_left ha (hp.nonneg n a))
  simpa only [window_entry _ _ _ hl hr, mul_one, ProbDist.sum_eq_one] using he

end Rati.SLT.DiscountProbe.ProbePlan
