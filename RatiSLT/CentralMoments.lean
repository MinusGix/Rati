/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CentralControl

/-! # Moment rates up to the central exponent

The same proof allows arbitrary design scales for experiments admitting
a simultaneous exponential envelope. For linear scores with a central
condition at η, it gives every q with q β < η.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {ι W Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} {S : Set W} {μ : Measure W} {K g : W → ℝ}
  {F L : ℕ → Ω → W → ℝ} {t : ℕ → ℝ} {l m l' m' p η β q : ℝ}

theorem HasMomentEnvelope.log_bounds (hf : HasMomentEnvelope P S K F t q)
    (hS : MeasurableSet S) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (ht : ∀ᶠ n in atTop, 2 ≤ t n) :
    ∃ (E : ℕ → Ω → ℝ) (a b : ℝ), BoundedExpMoment P E 1 ∧
      0 < a ∧ 0 < b ∧ q * (a + b) = 1 ∧ (∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 ≤ E n ω) ∧
      ∀ {ν : Measure W} {u v : ℝ}, HasLLCExponentsOn ν S K u v → ν S ≠ ⊤ →
        HasLogBounds P (fun n ω => ∫ w in S, F n ω w ∂ν) (fun n => laplaceScale u v (t n))
          E a b := by
  obtain ⟨E, a, b, he, ha, hb, heq, c, hc, C, hC, h⟩ := hf
  refine ⟨E, a, b, he, ha, hb, heq, h.mono (fun _ hn => hn.mono fun _ hω => hω.1), ?_⟩
  intro ν u v hv hν
  obtain ⟨A, hA, B, hB, hu⟩ := uniform_integral_bounds_explicit hv hS hν hK h₀ hc hC
  refine logBounds_of_comparison (ht.mono fun n hn => laplaceScale_pos (by linarith))
    (Eventually.of_forall fun n => (measurable_evidence hν (hF n)).aemeasurable) hA hB ?_
  filter_upwards [ht, h] with n ht' hn
  exact hn.mono fun ω hω => hu _ _ _ ht' _ (measurable_section (hF n) ω) hω.2

theorem HasMomentEnvelope.evidence (hf : HasMomentEnvelope P S K F t q)
    (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hμ : μ S ≠ ⊤)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (ht : ∀ᶠ n in atTop, 2 ≤ t n)
    (hq : 0 < q) :
    HasLogMomentRate P (fun n ω => ∫ w in S, F n ω w ∂μ)
      (fun n => laplaceScale l m (t n)) q := by
  obtain ⟨E, a, b, he, ha, hb, heq, hn, hu⟩ := hf.log_bounds hS hK h₀ hF ht
  have hr := hu h hμ
  refine HasLogBounds.moment (a := a + b) ?_ he hq heq
  obtain ⟨M, hM⟩ := hr.bound
  refine ⟨hr.scale, hr.positive, hr.measured, M, ?_⟩
  filter_upwards [hn, hM] with n h₀' h₁
  filter_upwards [h₀', h₁] with ω hω hω'
  constructor <;> nlinarith

theorem HasMomentEnvelope.cost (hf : HasMomentEnvelope P S K F t q)
    (h : HasLLCExponentsOn μ S K l m) (h' : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hμ : μ S ≠ ⊤) (hμ' : weightedPrior μ g S ≠ ⊤)
    (hF : ∀ n, Measurable (Function.uncurry (F n))) (ht : ∀ᶠ n in atTop, 2 ≤ t n)
    (hq : 0 < q) :
    HasLogMomentRate P (fun n ω => posteriorMean μ S g (F n ω))
      (fun n => t n ^ (l - l') * Real.log (t n) ^ (m' - m)) q := by
  obtain ⟨E, a, b, he, _, _, heq, _, hu⟩ := hf.log_bounds hS hK h₀ hF ht
  have hr := (hu h' hμ').div (hu h hμ)
  rw [add_comm b a] at hr
  refine (hr.moment he hq heq).congr ?_ ?_
  · exact Eventually.of_forall fun n => ae_of_all _ fun ω => (posteriorMean_eq_ratio hS hg hg₀).symm
  filter_upwards [ht] with n hn
  simp only [laplaceScale]
  rw [mul_div_mul_comm, ← Real.rpow_sub (by linarith : 0 < t n),
    ← Real.rpow_sub (Real.log_pos (show 1 < t n by linarith))]
  ring_nf

theorem HasLinearScores.cost (hl : HasLinearScores ι P S K L p)
    (hc : HasCentralBound P S L η)
    (h : HasLLCExponentsOn μ S K l m) (h' : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hμ : μ S ≠ ⊤) (hμ' : weightedPrior μ g S ≠ ⊤)
    (hL : ∀ n, Measurable (Function.uncurry (L n)))
    (hβ : 0 < β) (hq : 0 < q) (hs : q * β < η) :
    HasLogMomentRate P (fun n ω => gibbsCost μ S g (L n ω) (β * n))
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) q := by
  exact (hl.envelope hc h₀ hβ hq hs).cost h h' hS hg hg₀ hK h₀ hμ hμ'
    (fun n => Real.measurable_exp.comp (measurable_const.mul (hL n)).neg)
    ((eventually_ge_atTop (2 : ℕ)).mono fun _ hn => by exact_mod_cast hn) hq

end Rati.SLT
