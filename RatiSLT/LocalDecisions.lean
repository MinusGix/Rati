/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalRates

/-!
# Posterior decisions near an upper cost bound
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning Asymptotics MeasureTheory Set Filter

variable {W J : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
  {u : ℕ → ℝ} {v : W → ℕ → ℝ} {d : ∀ n, J → Fin n → ℝ} {t : ℕ → ℝ}
  {H : ℕ → W → ℝ} {S : ℕ → Set W} {g f : W → ℝ} {r s : ℕ → ℝ}
  {n : ℕ} (h : LocalRates μ u v d t H S r)

theorem report_complement (hμ : 0 < μ.real univ) (hv : Measurable v)
    (hg : Integrable g μ) (a : Row n) :
    report μ v (fun w => 1 - g w) n a = 1 - report μ v g n a := by
  simp only [report,posteriorMean,setIntegral_univ,sub_mul,one_mul]
  rw [integral_sub (likelihood_integrable hv a) (weighted_integrable hv hg n a),sub_div,
    div_self (likelihood_positive hμ hv a).ne']

omit [IsFiniteMeasure μ] in
theorem report_mono (hv : Measurable v) (hf : Integrable f μ)
    (hg : Integrable g μ) (hfg : ∀ᵐ w ∂μ, f w ≤ g w) (a : Row n) :
    report μ v f n a ≤ report μ v g n a := by
  simp only [report,posteriorMean,setIntegral_univ]
  exact div_le_div_of_nonneg_right
    (integral_mono_ae (weighted_integrable hv hf n a) (weighted_integrable hv hg n a)
      (hfg.mono fun w hw => mul_le_mul_of_nonneg_right hw ((model _ _ w).nonneg a)))
    (integral_nonneg fun w => (model _ _ w).nonneg a)

include h

theorem LocalRates.supported : Measurable v ∧ 0 < μ.real univ := by
  obtain ⟨a,ha,hl⟩ := h.local_mass
  obtain ⟨n,hd,hp,hu⟩ := (h.detection.and (h.positive.and hl)).exists
  exact ⟨hd.path,(mul_pos ha hp).trans_le
    (hu.trans ((locality_restrict u hd.path n _).trans (locality_le u hd.path n)))⟩

theorem LocalRates.complement [Finite J] [Nonempty J]
    (hg : LossBounds μ H S (fun w => 1 - g w) s) :
    HasLogRate (truth u) (fun n x => 1 - report μ v g n x) s ∧
      (fun n => (truth u n).expect (fun x => 1 - report μ v g n x)) =Θ[atTop] s := by
  have hi : Integrable g μ := by
    exact ((integrable_const (1 : ℝ)).sub hg.integrable).congr
      (Eventually.of_forall fun _ => sub_sub_cancel _ _)
  have he : report μ v (fun w => 1 - g w) = fun n x => 1 - report μ v g n x :=
    funext fun _ => funext fun x => report_complement h.supported.2 h.supported.1 hi x
  have hr := h.risk hg
  rwa [he] at hr

end Rati.SLT.BinaryEvidence
