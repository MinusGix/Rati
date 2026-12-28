/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RelativeLoss

/-!
# From local prior mass to two-sided posterior rates

A finite set of contrasts, a possibly moving set of alternatives,
and a reference scale determine the evidence and posterior risk.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning Asymptotics MeasureTheory Filter Set

variable {W J : Type*} [MeasurableSpace W]

/-- The local and test integrals match at scale r. A smaller
set S can supply the entire lower bound. -/
structure LocalRates (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ)
    (d : ∀ n, J → Fin n → ℝ) (t : ℕ → ℝ) (H : ℕ → W → ℝ)
    (S : ℕ → Set W) (r : ℕ → ℝ) : Prop where
  detection : ∀ᶠ n in atTop, Detection μ u v (d n) (t n) (H n)
  positive : ∀ᶠ n in atTop, 0 < r n
  local_mass : ∃ a > (0 : ℝ), ∀ᶠ n in atTop, a * r n ≤ locality (μ.restrict (S n)) u v n
  test_mass : ∃ b > (0 : ℝ), ∀ᶠ n in atTop, testMass μ (H n) ≤ b * r n

/-- The loss is at least a constant times s on the local set and
at most a constant times s times a controlled exponential elsewhere. -/
structure LossBounds (μ : Measure W) (H : ℕ → W → ℝ) (S : ℕ → Set W)
    (g : W → ℝ) (s : ℕ → ℝ) : Prop where
  integrable : Integrable g μ
  nonneg : ∀ᵐ w ∂μ, 0 ≤ g w
  positive : ∀ᶠ n in atTop, 0 < s n
  lower : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ᵐ w ∂μ.restrict (S n), c * s n ≤ g w
  upper : ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ᵐ w ∂μ, |g w| ≤ C * s n * detectMoment (H n) w

variable [Finite J] [Nonempty J] {μ : Measure W} [IsFiniteMeasure μ]
  {u : ℕ → ℝ} {v : W → ℕ → ℝ} {d : ∀ n, J → Fin n → ℝ} {t : ℕ → ℝ}
  {H : ℕ → W → ℝ} {S : ℕ → Set W} {g : W → ℝ} {r s : ℕ → ℝ}
  (h : LocalRates μ u v d t H S r)

include h

theorem LocalRates.evidence : HasLogRate (truth u) (evidenceAt μ u v) r := by
  obtain ⟨a,ha,hl⟩ := h.local_mass
  obtain ⟨b,hb,hu⟩ := h.test_mass
  refine evidence_log_rate (d' := d) (t' := t) (H' := H) ha hb ?_
  filter_upwards [h.detection,h.positive,hl,hu] with n hn hp hl' hu'
  exact ⟨hn,hp,hl'.trans (locality_restrict u hn.path _ _),hu'⟩

theorem LocalRates.risk (hg : LossBounds μ H S g s) :
    HasLogRate (truth u) (report μ v g) s ∧
      (fun n => (truth u n).expect (report μ v g n)) =Θ[atTop] s := by
  let := Fintype.ofFinite J
  obtain ⟨a,ha,hl⟩ := h.local_mass
  obtain ⟨b,hb,hu⟩ := h.test_mass
  obtain ⟨c,hc,hg₁⟩ := hg.lower
  obtain ⟨C,hC,hg₂⟩ := hg.upper
  let K := C * (Real.sqrt (2 * Fintype.card J) * b / a)
  have hm : ∀ᶠ n in atTop, (truth u n).expect (report μ v g n) ≤ K * s n := by
    filter_upwards [h.detection,h.positive,hl,hu,hg.positive,hg₂] with n hn hp hl' hu' hs he
    refine (hn.report_mean ha hp (hl'.trans (locality_restrict u hn.path _ _)) hu'
      hg.integrable (mul_pos hC hs).le he).trans_eq ?_
    exact mul_right_comm _ _ _
  suffices he : HasLogRate (truth u) (report μ v g) s from ⟨he,he.mean_order hm⟩
  refine ⟨|Real.log c| + 2 * (a⁻¹ + b * Real.sqrt 2 + Fintype.card J * Real.sqrt 2) + K,
    by unfold K; positivity,?_⟩
  filter_upwards [h.detection,h.positive,hl,hu,hg.positive,hg₁,hm] with n hn hp hl' hu' hs he hh
  exact ⟨hs,hn.log_loss ha hp hl' hu' hc hs hg.integrable hg.nonneg he hh⟩

end Rati.SLT.BinaryEvidence
