/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalLocality

/-!
# Almost sure concentration in the two observable coordinates

The cutoff uses log I. At the critical speed I is only of order
log n. Testing an entire block with the same two contrasts makes
this sufficient even there.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set BinaryEvidence BinaryRegression Contrast
open scoped Topology

variable {x b : ℝ} {n : ℕ} {W : Type*} [MeasurableSpace W] {f α : W → ℝ}

def tailRate (b : ℝ) (n : ℕ) := (info b n ^ 4)⁻¹

def outside (f α : W → ℝ) (x b K : ℝ) (n : ℕ) :=
  {w | K * lossScale b n ≤ error x b n (f w, α w) ^ 2}

theorem tail_summable (hb : b ∈ Icc 0 (1 / 2)) :
    Summable fun j : ℕ => tailRate b (2^j) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ((Real.summable_nat_pow_inv.mpr (show 1 < 4 by decide)).mul_left
    ((Real.log 2 / 4) ^ 4)⁻¹).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Dyadic.pow_atTop.eventually (eventually_valid hb), eventually_ge_atTop 1]
    with j hj hj'
  have hi := hj.log_le_info
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hi
  have ht : Real.log 2 / 4 * (j : ℝ) ≤ info b (2^j) := by linarith
  have hp : 0 < (j : ℝ) := by exact_mod_cast hj'
  simp only [tailRate, Real.norm_of_nonneg (by positivity : 0 ≤ (info b (2^j) ^ 4)⁻¹)]
  rw [← mul_inv, ← mul_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ht 4)

theorem measurable_error (hf : Measurable f) (ha : Measurable α) (x b : ℝ) (n : ℕ) :
    Measurable (fun w => error x b n (f w, α w)) := by
  simp only [error, terminal, deviation]
  fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {μ : Measure W} [IsFiniteMeasure μ]

omit [IsProbabilityMeasure P] in
theorem prefix_law (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X) (m : ℕ) :
    MeasurePreserving (history X m) P (truth (path x b) m).toPMF.toMeasure := by
  have hp : IsProbeSample P (cumulative (decay b) m) x (fun i : Fin m => X i) :=
    ⟨fun i => hs.law i, hs.indep.precomp Fin.val_injective⟩
  exact hp.joint_law

theorem ae_tail (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)
    (ht : Thick μ f α x b) (hb : b ∈ Icc 0 (1 / 2)) (hx : |x| ≤ 1) (hx' : x ≠ 0)
    (hf : Measurable f) (ha : Measurable α) (hu : ∀ᵐ w ∂μ, |f w| ≤ 1 ∧ 0 ≤ α w) :
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∃ k : ℕ, n ∈ Icc k (2 * k) ∧
      |probability μ (sequence f α) (outside f α x b K k)
        n (history X n ω)| < tailRate b k := by
  obtain ⟨p, hp, he⟩ := ht.local hb hf ha (hu.mono fun _ h => h.1)
  have hc := coefficient_pos hx'
  let K := (2*p + 16) / coefficient x
  refine ⟨K, by unfold K; positivity, ae_blocks (J := Bool) (prefix_law hs)
    (sequence_measurable hf ha) (tail_summable hb) ?_⟩
  filter_upwards [he, eventually_valid hb] with n hn hv
  have hi := hv.ip
  have hl := Real.log_nonneg (by linarith only [hv.log_le_info, hv.large] : 1 ≤ info b n)
  refine ⟨measurableSet_le measurable_const ((measurable_error hf ha x b n).pow_const 2),
    by unfold tailRate; positivity, pair b n, 10 * info b n, (2*p+16)*Real.log (info b n),
    by positivity, hv.pair_upper, by positivity, ?_, ?_⟩
  · filter_upwards [hu] with w hw hw'
    obtain ⟨j, hj⟩ := hv.detect (w := (f w, α w)) hx hx' hw.1 hw.2
    refine ⟨j, le_trans ?_ hj⟩
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hw' (mul_pos hc hi).le)) (by positivity)
    unfold K lossScale
    field_simp
  · refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hn (sq_nonneg _))
    unfold tailRate
    rw [← Real.exp_log hi, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul,
      ← Real.exp_add, Real.log_exp]
    congr 1
    push_cast
    ring

end Rati.SLT.DiscountProbe.Ages.SpeedBand
