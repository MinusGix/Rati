/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CornerPrior
import RatiSLTExamples.SignalSharp

/-!
# Volume upper bound when the signal cannot compensate for decay

The same argument covers a known speed at any nonzero signal and
a one-sided speed prior at a maximal signal.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open BinaryEvidence MeasureTheory Filter Set
open scoped Topology

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {ν : Measure ℝ} [IsFiniteMeasure ν] {x b R : ℝ} {n : ℕ}
  {k q : ℕ} {f : U → ℝ} {M : ℝ → ℝ}

/-- A fixed speed or a speed on the constrained side of a maximal signal. -/
def constrained (x b α : ℝ) : Prop := α = b ∨ |x| = 1 ∧ b ≤ α

theorem Valid.constrained_bound (h : Valid b n) (hx : |x| ≤ 1) (hx' : x ≠ 0)
    {w : ℝ × ℝ} (hw : |w.1| ≤ 1) (ha : constrained x b w.2)
    (he : error x b n w < 1 / 2) :
    |w.1-x| ≤ 2 * error x b n w ∧ Real.log n * |w.2-b| ≤ 2 * error x b n w := by
  rcases ha with ha|⟨hx₁,ha⟩
  · have hp := (error_mem x b n w).1
    have h₁ : |terminal x b n w - 1| ≤ error x b n w := by
      have hh : error x b n w < 1 := by linarith
      unfold error deviation at hh ⊢
      rw [min_eq_right (lt_of_not_ge fun h' => hh.not_ge (le_min le_rfl h')).le]
      exact le_max_left _ _
    rw [terminal,ha,sub_self,mul_zero,Real.exp_zero,mul_one,
      show w.1 / x - 1 = (w.1-x)/x by rw [sub_div,div_self hx'],abs_div,
      div_le_iff₀ (abs_pos.mpr hx')] at h₁
    rw [ha,sub_self,abs_zero,mul_zero]
    exact ⟨h₁.trans (by linarith only [hp,mul_le_of_le_one_right hp hx]),by positivity⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  exact h.one_way hx₁ hw ha he

theorem corner_volume_upper (hf : SignalMass μ f x k) (hν : SpeedEnvelope ν b q M)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))
    (hs : ∀ᵐ α ∂ν, constrained x b α) :
    ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      R * noise b n ≤ ε →
      (μ.prod ν).real (sublevel f x b n R) ≤ R ^ (1 + k + q) * (C * cornerScale b k M n) := by
  obtain ⟨ε,hε,A,hA,hu⟩ := hf.upper
  obtain ⟨B,hB,hg⟩ := hν.upper
  refine ⟨min (1/4) (ε/2),by positivity,2*A*2^k*(B*2^q),by positivity,?_⟩
  filter_upwards [eventually_valid hb,(cornerWidth_zero hb).eventually hg,hν.corner_positive hb]
    with n h hn hm R hr he
  obtain ⟨hl,he'⟩ := le_min_iff.mp he
  have hp := zero_lt_one.trans_le hr
  let r := 2*R*noise b n
  let S := signalBall f x r
  let T := Icc (b - 2*R*cornerWidth b n) (b + 2*R*cornerWidth b n)
  have hi := h.noise_pos
  have hr' : 0 < r := by unfold r; positivity
  have hsub : sublevel f x b n R ≤ᵐ[μ.prod ν] S ×ˢ T := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf.bounded,
      Measure.quasiMeasurePreserving_snd.ae hs] with w hw ha
    intro hw'
    change error x b n (f w.1,w.2) ≤ R * noise b n at hw'
    obtain ⟨hz,hd⟩ := h.constrained_bound (w := (f w.1,w.2)) hx hx' hw ha
      (by linarith only [hw',hl])
    have ht : |w.2-b| ≤ 2*R*cornerWidth b n := by
      rw [← mul_le_mul_iff_right₀ h.lp,mul_left_comm (Real.log n) (2*R),h.corner_log]
      linarith only [hw',hd]
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht
    exact ⟨show |f w.1-x| ≤ 2*R*noise b n by linarith only [hz,hw'],
      by constructor <;> linarith only [h₁,h₂]⟩
  have ht : (μ.prod ν).real (sublevel f x b n R) ≤ (μ.prod ν).real (S ×ˢ T) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  rw [measureReal_prod_prod] at ht
  have hu' := hu x r hr' (by unfold r; rw [sub_self,abs_zero]; linarith only [he'])
  rw [sub_self,abs_zero,zero_add] at hu'
  refine (ht.trans (mul_le_mul hu' (hn (2*R) (by linarith)) measureReal_nonneg
    (by positivity))).trans_eq ?_
  unfold r cornerScale
  simp only [mul_pow,pow_add,pow_one]
  ring

theorem corner_level_volume (hf : SignalMass μ f x k) (hν : SpeedEnvelope ν b q M)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))
    (hs : ∀ᵐ α ∂ν, constrained x b α) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ, 1 ≤ s →
      (μ.prod ν).real {w | discrepancy f x b n w ≤ s} ≤
        s ^ degree k q * (C * cornerScale b k M n) :=
  volume_of_sublevel hx' hb (extend_volume (by unfold degree; omega)
    (hν.corner_floor hb k) (hν.corner_scale_pos hb k) (corner_volume_upper hf hν hx hx' hb hs))

end Rati.SLT.DiscountProbe.Ages.SpeedBand
