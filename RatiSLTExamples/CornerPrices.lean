/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CornerAtom
import RatiSLTExamples.SignalPrices

/-!
# Opposite decisions from two well-specified speed intervals

At |x| = 1 and a fixed speed below criticality, cutting the speed
interval at the truth changes the rate. Choose the price of safety
between the two residual scales. The result is simultaneous over
model weights chosen on the very same history.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter Set MeasureTheory Asymptotics BinaryEvidence UnknownSpeed
open scoped Topology

variable {a b c x : ℝ} {Y Z : Weight}

theorem uniform_corner (hbc : b < c) (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2)) :
    SharpRates flat id (uniformSpeed hbc) x b (cornerScale b 0 id) (noise b) (cornerWidth b) ∧
      SharpRates cube productSignal (uniformSpeed hbc) x b (cornerScale b 1 id)
        (noise b) (cornerWidth b) :=
  corner_both (faster_mass_uniform hbc hb.1 le_rfl hbc) hx hb
    ((speed_mem hbc).mono fun _ h => h.1)

theorem load_atTop (hb : b < 1 / 2) : Tendsto (load b) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (f := fun n : ℕ => (1 - 2*b) * Real.log n / 4) ?_
    ((ht.const_mul_atTop (by linarith : 0 < 1 - 2*b)).atTop_div_const (by norm_num : (0:ℝ) < 4))
  exact fun _ => le_add_of_nonneg_left (by norm_num)

def middleGap (b : ℝ) (n : ℕ) := Real.sqrt (load b n) * noise b n

theorem middleGap_bounds (hb : b ∈ Ico 0 (1 / 2)) :
    (∀ᶠ n in atTop, 0 < middleGap b n) ∧
    noise b =o[atTop] middleGap b ∧ middleGap b =o[atTop] rewardWidth b := by
  have hv := eventually_valid (Ico_subset_Icc_self hb)
  have hs := (Real.tendsto_sqrt_atTop.comp (load_atTop hb.2)).inv_tendsto_atTop
  have hp : ∀ᶠ n in atTop, 0 < middleGap b n :=
    hv.mono fun _ h => mul_pos (Real.sqrt_pos.mpr h.hp) h.noise_pos
  refine ⟨hp,(isLittleO_iff_tendsto' (hp.mono fun _ h he => (h.ne' he).elim)).mpr ?_,
    (isLittleO_iff_tendsto' (hv.mono fun _ h he => (h.reward_pos.ne' he).elim)).mpr ?_⟩
  · refine hs.congr' ?_
    filter_upwards [hv] with n h
    have := h.noise_pos
    have := h.hp
    simp only [middleGap,Pi.inv_apply,Function.comp_apply]
    field_simp
  refine hs.congr' ?_
  filter_upwards [hv] with n h
  have := h.noise_pos
  have := h.hp
  simp only [middleGap,rewardWidth,Pi.inv_apply,Function.comp_apply]
  field_simp
  rw [Real.sq_sqrt h.hp.le]

theorem ResidualRate.extreme {r : ℕ → ℝ} (hy : ResidualRate x b r Y)
    (hz : ResidualRate x b r Z) :
    ResidualRate x b r (fun n a => max (Y n a) (Z n a)) ∧
      ResidualRate x b r (fun n a => min (Y n a) (Z n a)) := by
  constructor <;> refine hy.between hz ?_ <;> filter_upwards with n a
  · rcases le_total (Y n a) (Z n a) with h|h
    · rw [max_eq_right h]
      exact ⟨min_le_right _ _,le_max_right _ _⟩
    rw [max_eq_left h]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  rcases le_total (Y n a) (Z n a) with h|h
  · rw [min_eq_left h]
    exact ⟨min_le_left _ _,le_max_left _ _⟩
  rw [min_eq_right h]
  exact ⟨min_le_right _ _,le_max_right _ _⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)

include hs

theorem gap_reversal (hb : b ∈ Ico 0 (1 / 2))
    (hy : ResidualRate x b (rewardWidth b) Y) (hz : ResidualRate x b (noise b) Z) :
    Tendsto (fun n => P.real {ω | ¬ (
      Y n (history X n ω) < 1 - middleGap b n ∧
      1 - middleGap b n < Z n (history X n ω))}) atTop (𝓝 0) := by
  obtain ⟨hp,h₁,h₂⟩ := middleGap_bounds hb
  have ht := ((hy.actions hs hp).1 h₂).add ((hz.actions hs hp).2 h₁)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards with n
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω h
  exact or_iff_not_imp_left.mpr fun he => le_of_not_gt fun hl => h ⟨lt_of_not_ge he,hl⟩

/-- Both models with [a,c] recommend deploying and both with [b,c]
recommend safety. The strict comparison survives any model averaging,
even if the two learners pick their weights after seeing the record. -/
theorem interval_reversal (hx : |x| = 1) (ha : 0 ≤ a) (hab : a < b)
    (hbc : b < c) (hb : b < 1 / 2) :
    let ν := uniformSpeed (hab.trans hbc)
    let η := uniformSpeed hbc
    Tendsto (fun n => P.real {ω | ¬ (
      max (fullDirect ν n (history X n ω)) (fullLatent ν n (history X n ω)) <
        1 - middleGap b n ∧
      1 - middleGap b n <
        min (fullDirect η n (history X n ω)) (fullLatent η n (history X n ω)))})
      atTop (𝓝 0) := by
  intro ν η
  have hl := ha.trans hab.le
  have hv : b ∈ Icc 0 (1 / 2) := ⟨hl,hb.le⟩
  have hν : SpeedMass ν b 1 id := speed_mass_uniform (hab.trans hbc) ha hab hbc.le
  have hη : FasterMass η b 1 id := faster_mass_uniform hbc hl le_rfl hbc
  have hη' : ∀ᵐ α ∂η, b ≤ α := (speed_mem hbc).mono fun _ h => h.1
  have h₁ := boundary_decisions hν hx hv
  have h₂ := (corner_models hη hx hv hη').decisions hx
  have hy := (h₁.1.extreme h₁.2).1
  have hz := (h₂.1.extreme h₂.2).2
  have h := gap_reversal hs ⟨hl,hb⟩ hy hz
  exact h

end Rati.SLT.DiscountProbe.Ages.SpeedBand
