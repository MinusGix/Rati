/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EvidenceComparison
import RatiSLT.LogRate

/-!
# A log-evidence bound from two Laplace integrals

Only one projection needs to separate alternatives. If the integral
for total energy is at least a times a reference scale and the one
for separation is at most b times that same scale, the mean absolute
log error stays bounded. This applies directly to continuous priors.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression DiscountProbe MeasureTheory Filter SingularLearningTheory

private theorem log_upper {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (p : ℝ) :
    Real.log x - Real.log r ≤ r⁻¹ * (x * Real.exp (-p)) + p := by
  have he := Real.log_le_sub_one_of_pos
    (by positivity : 0 < r⁻¹ * (x * Real.exp (-p)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_mul hx.ne'
    (Real.exp_pos _).ne', Real.log_exp] at he
  linarith

private theorem log_pair {a x y r p : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hx : 0 < x) (hy : 0 < y) (h : (a * r) ^ 2 ≤ x * y) :
    |Real.log x - Real.log r| ≤ 2 * |Real.log a| + (p +
      (r⁻¹ * (x * Real.exp (-p)) + r⁻¹ * (y * Real.exp (-p)))) := by
  have he := Real.log_le_log (by positivity : 0 < (a*r)^2) h
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul ha.ne' hr.ne',
    Real.log_mul hx.ne' hy.ne'] at he
  rw [abs_le]
  have h₁ : 0 ≤ r⁻¹ * (x * Real.exp (-p)) := by positivity
  have h₂ : 0 ≤ r⁻¹ * (y * Real.exp (-p)) := by positivity
  constructor
  · linarith only [he, log_upper hy hr p, neg_le_abs (Real.log a), h₁]
  · linarith only [log_upper hx hr p, h₂, abs_nonneg (Real.log a)]

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
  {v : W → ℕ → ℝ} {n : ℕ} {t a b r : ℝ} {d : Fin n → ℝ}

theorem log_bound (hv : Measurable v) (ht : 0 < t) (hd : strength d ≤ t)
    (ha : 0 < a) (hr : 0 < r)
    (hl : a * r ≤ mass μ (energy v n)) (hu : mass μ (separation v d t) ≤ b * r) :
    (∀ x, 0 < marginal μ v n x) ∧
    (reference n).expect (fun x => |Real.log (marginal μ v n x) - Real.log r|) ≤
      2 * |Real.log a| + (1 / 4 + (b * Real.sqrt 2 + b * Real.sqrt 2)) := by
  have hp (x : Row n) := (pow_le_pow_left₀ (mul_pos ha hr).le hl 2).trans (mass_sq_le hv μ n x)
  have hpos (x : Row n) : 0 < marginal μ v n x ∧ 0 < marginal μ (-v) n x := by
    have h := (sq_pos_of_pos (mul_pos ha hr)).trans_le (hp x)
    exact ⟨pos_of_mul_pos_left h (marginal_nonneg hv.neg μ n x),
      pos_of_mul_pos_right h (marginal_nonneg hv μ n x)⟩
  have hb (u : W → ℕ → ℝ) (hm : Measurable u) (he : separation u d t = separation v d t) :
      (reference n).expect (fun x => r⁻¹ * (marginal μ u n x * screen d t x)) ≤
        b * Real.sqrt 2 := by
    have h := marginal_upper hm μ ht hd
    rw [he] at h
    rw [ProbDist.expect_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_right hu (by positivity))) (inv_nonneg.mpr hr.le)).trans_eq ?_
    field_simp
  refine ⟨fun x => (hpos x).1, ?_⟩
  have he := (reference n).expect_mono (fun x => log_pair (p := penalty d t x) ha hr
    (hpos x).1 (hpos x).2 (hp x))
  simp only [ProbDist.expect_add, ProbDist.expect_const] at he
  exact he.trans (add_le_add le_rfl
    (add_le_add (penalty_mean ht hd) (add_le_add (hb v hv rfl) (hb (-v) hv.neg
      (separation_neg _ _ _)))))

/-- A deterministic criterion for a stochastic evidence estimate. -/
theorem log_rate (hv : Measurable v) {r t : ℕ → ℝ} {D : Design}
    (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ n in atTop, 0 < r n ∧ 0 < t n ∧ strength (D n) ≤ t n ∧
      a * r n ≤ mass μ (energy v n) ∧ mass μ (separation v (D n) (t n)) ≤ b * r n) :
    HasLogRate reference (marginal μ v) r := by
  refine ⟨2 * |Real.log a| + (1 / 4 + (b * Real.sqrt 2 + b * Real.sqrt 2)), by positivity, ?_⟩
  filter_upwards [h] with n hn
  exact ⟨hn.1, log_bound hv hn.2.1 hn.2.2.1 ha hn.1 hn.2.2.2.1 hn.2.2.2.2⟩

theorem history_rate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → Bool} (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    {r : ℕ → ℝ} {Y : Weight} (h : HasLogRate reference Y r) :
    HasRateInProbability P (fun n ω => Y n (history X n ω)) r :=
  h.rate (fun n => (fair_prefix hiid n).joint_law)

end Rati.SLT.BinaryEvidence
