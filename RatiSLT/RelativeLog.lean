/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Detection

/-!
# Relative free energy at an arbitrary truth

The required deterministic estimates are a lower bound on a local
integral and an upper bound on the integral of the test error. The
result controls the mean absolute error in log evidence.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression Contrast DiscountProbe MeasureTheory Filter Set

variable {W J : Type*} [MeasurableSpace W] [Nonempty J]
  {μ : Measure W} [IsFiniteMeasure μ] {u : ℕ → ℝ} {v : W → ℕ → ℝ}
  {n : ℕ} {d : J → Fin n → ℝ} {t a b r : ℝ} {H : W → ℝ}

private theorem log_screen {z s L : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hz : 0 < z) (hs : 0 < s) (hl : a * r ≤ L) :
    |Real.log z - Real.log r| ≤ a⁻¹ * (L / z) + r⁻¹ * (z * s⁻¹) + s := by
  have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < r⁻¹ * (z * s⁻¹))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_inv,Real.log_mul hz.ne'
    (by positivity), Real.log_inv] at hu
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hr hz)
  rw [Real.log_div hr.ne' hz.ne'] at h₁
  have h₂ : r / z ≤ a⁻¹ * (L / z) := by
    rw [le_inv_mul_iff₀ ha, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hl hz.le
  have hp : 0 ≤ r⁻¹ * (z * s⁻¹) := by positivity
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,hu,Real.log_le_sub_one_of_pos hs,hp,
    (div_pos hr hz).le,hs]

theorem Detection.log_bound [Fintype J] (h : Detection μ u v d t H) (ha : 0 < a) (hr : 0 < r)
    (hl : a * r ≤ locality μ u v n) (hu : testMass μ H ≤ b * r) :
    (∀ x, 0 < evidenceAt μ u v n x) ∧
    (truth u n).expect (fun x => |Real.log (evidenceAt μ u v n x) - Real.log r|) ≤
      a⁻¹ + b * Real.sqrt 2 + Fintype.card J * Real.sqrt 2 := by
  have hp := (mul_pos ha hr).trans_le hl
  have hg := evidence_pos (hp.trans_le (locality_le u h.path n)) u h.path (n := n)
  let f := inflation (fun i : Fin n => u i) d t
  refine ⟨hg, ?_⟩
  have he := (truth u n).expect_mono (fun x => log_screen ha hr (hg x)
    (show 0 < f x from inflation_pos _ _ _ _) hl)
  simp only [ProbDist.expect_add, ProbDist.expect_const_mul] at he
  have h₁ : a⁻¹ * (truth u n).expect (fun x => locality μ u v n / evidenceAt μ u v n x)
      ≤ a⁻¹ := mul_le_of_le_one_right (by positivity) (evidence_inverse h.path hp)
  have h₂ : r⁻¹ * (truth u n).expect (fun x => evidenceAt μ u v n x * (f x)⁻¹)
      ≤ b * Real.sqrt 2 := by
    refine (mul_le_mul_of_nonneg_left (h.screened.trans
      (mul_le_mul_of_nonneg_right hu (by positivity))) (inv_nonneg.mpr hr.le)).trans_eq ?_
    field_simp
  have h₃ : (truth u n).expect f ≤ Fintype.card J * Real.sqrt 2 := by
    have hi := inflation_bound h.pos h.strength_le (fun i : Fin n => u i) (fun i => u i)
    rw [sub_self] at hi
    simpa [strength,truth,f] using hi
  exact he.trans (add_le_add (add_le_add h₁ h₂) h₃)

variable {d' : ∀ n, J → Fin n → ℝ} {t' r' : ℕ → ℝ} {H' : ℕ → W → ℝ}

theorem evidence_log_rate [Finite J] (ha : 0 < a) (hb : 0 < b)
    (h : ∀ᶠ n in atTop, Detection μ u v (d' n) (t' n) (H' n) ∧ 0 < r' n ∧
      a * r' n ≤ locality μ u v n ∧ testMass μ (H' n) ≤ b * r' n) :
    HasLogRate (truth u) (evidenceAt μ u v) r' := by
  let := Fintype.ofFinite J
  refine ⟨a⁻¹ + b * Real.sqrt 2 + Fintype.card J * Real.sqrt 2, by positivity, ?_⟩
  filter_upwards [h] with n hn
  exact ⟨hn.2.1, hn.1.log_bound ha hn.2.1 hn.2.2.1 hn.2.2.2⟩

end Rati.SLT.BinaryEvidence
