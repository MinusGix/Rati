/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductMixture
import RatiSLTExamples.SignalEndpoint

/-!
# Selection or averaging at the signal boundary

The common sharp cost rate holds for any mixture weight in [0,1],
including weights selected on the same record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning Filter MeasureTheory Set BinaryEvidence ProductModel

variable {x b : ℝ} {Y Z W : Weight} {r : ℕ → ℝ}

theorem ResidualRate.between (hy : ResidualRate x b r Y) (hz : ResidualRate x b r Z)
    (hw : ∀ᶠ n in atTop, ∀ a,
      1 - W n a ∈ Icc (min (1 - Y n a) (1 - Z n a)) (max (1 - Y n a) (1 - Z n a))) :
    ResidualRate x b r W := by
  have h := hy.log.between hz.log (W := fun n a => 1 - W n a) hw
  obtain ⟨C,_,hc⟩ := hy.log.mean_upper hy.mean.1
  obtain ⟨D,_,hd⟩ := hz.log.mean_upper hz.mean.1
  obtain ⟨_,_,hp⟩ := hy.log
  obtain ⟨_,_,hq⟩ := hz.log
  refine ⟨h,h.mean_order (C := C+D) ?_⟩
  filter_upwards [hw,hc,hd,hp,hq] with n hn h₁ h₂ h₃ h₄
  rw [add_mul]
  refine le_trans ((truth (path x b) n).expect_mono ?_) ((le_of_eq
    (ProbDist.expect_add _ _ _)).trans (add_le_add h₁ h₂))
  exact fun a => (hn a).2.trans (max_le (le_add_of_nonneg_right (h₄.2.1 a).le)
    (le_add_of_nonneg_left (h₃.2.1 a).le))

theorem ResidualRate.mix (hy : ResidualRate x b r Y) (hz : ResidualRate x b r Z)
    (p : Weight) (hp : ∀ᶠ n in atTop, ∀ a, p n a ∈ Icc (0 : ℝ) 1) :
    ResidualRate x b r (fun n a => p n a * Y n a + (1 - p n a) * Z n a) := by
  refine hy.between hz ?_
  filter_upwards [hp] with n hn a
  have h := (hn a).1
  have h' := sub_nonneg.mpr (hn a).2
  let y := 1 - Y n a
  let z := 1 - Z n a
  constructor
  · linarith only [mul_le_mul_of_nonneg_left (min_le_left y z) h,
      mul_le_mul_of_nonneg_left (min_le_right y z) h']
  linarith only [mul_le_mul_of_nonneg_left (le_max_left y z) h,
    mul_le_mul_of_nonneg_left (le_max_right y z) h']

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q : ℕ} {M : ℝ → ℝ}

/-- A weight may even be zero or one on every record. -/
theorem boundary_mix (hν : SpeedMass ν b q M) (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2))
    (p : Weight) (hp : ∀ᶠ n in atTop, ∀ a, p n a ∈ Icc (0 : ℝ) 1) :
    ResidualRate x b (rewardWidth b) (fun n a =>
      p n a * fullDirect ν n a + (1 - p n a) * fullLatent ν n a) := by
  obtain ⟨hd,hl⟩ := boundary_decisions hν hx hb
  exact hd.mix hl p hp

theorem average_value {n : ℕ} (a : Row n) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    rewardCost ρ 2 (fullLikelihood ν a) =
      directProb ρ (fullLikelihood ν a) * fullDirect ν n a +
        (1 - directProb ρ (fullLikelihood ν a)) * fullLatent ν n a := by
  have hc := continuous_fullLikelihood ν a
  have hp := fullLikelihood_pos (ν := ν) a
  rw [direct_model_full,latent_model_full,average_eq hc hp,balance hc hp hρ]
  ring

theorem ResidualRate.average
    (hd : ResidualRate x b r (fullDirect ν)) (hl : ResidualRate x b r (fullLatent ν))
    (ρ : Weight) (hρ : ∀ n a, 0 ≤ ρ n a) :
    ResidualRate x b r (fun n a => rewardCost (ρ n a) 2 (fullLikelihood ν a)) := by
  have he := fun (n : ℕ) (a : Row n) => average_value (ν := ν) a (hρ n a)
  simp_rw [he]
  refine hd.mix hl (fun n a => directProb (ρ n a) (fullLikelihood ν a)) ?_
  filter_upwards with n a
  have hc := continuous_fullLikelihood ν a
  have hp := fullLikelihood_pos (ν := ν) a
  exact ⟨(directProb_pos hc hp (hρ n a)).le,directProb_le_one hc hp (hρ n a)⟩

theorem boundary_average (hν : SpeedMass ν b q M)
    (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2))
    (ρ : Weight) (hρ : ∀ n a, 0 ≤ ρ n a) :
    ResidualRate x b (rewardWidth b)
      (fun n a => rewardCost (ρ n a) 2 (fullLikelihood ν a)) := by
  obtain ⟨hd,hl⟩ := boundary_decisions hν hx hb
  exact hd.average hl ρ hρ

end Rati.SLT.DiscountProbe.Ages.SpeedBand
