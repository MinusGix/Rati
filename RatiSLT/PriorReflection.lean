/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiberLimit

/-! # What the magnitude of the reward can reveal

Reflection of the prior keeps latent evidence and even posterior
payoffs fixed. If the even part of the prior is constant, every
even payoff agrees exactly with its uniform-prior value.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ}
variable {m : ℕ} {v : ℝ → ℝ}

def mirror (w : ℝ → ℝ) (x : ℝ) := w (-x)

theorem latent_reflect (F w : ℝ → ℝ) : latent F (mirror w) = latent F w := by
  have he := unit_reflect (fun x => w x * slice F x)
  simp only [slice_even] at he
  rw [latent, latent, ← he]
  rfl

theorem latentMean_reflect (F w : ℝ → ℝ) : latentMean F (mirror w) = latentMean F w := by
  rw [latentMean, latentMean, latent_reflect]

theorem rewardMean_mirror (hc : Continuous F) (hp : ∀ x, 0 < F x) (w g : ℝ → ℝ) :
    rewardMean (mirror w) (slice F) g = rewardMean w (slice F) (mirror g) := by
  rw [rewardMean_latent hc hp, rewardMean_latent hc hp, latentMean_reflect,
    ← latentMean_reflect F (fun x => mirror g x * w x)]
  congr 2
  ext x
  simp only [mirror, neg_neg]

theorem rewardMean_mirror_id (hc : Continuous F) (hp : ∀ x, 0 < F x) (w : ℝ → ℝ) :
    rewardMean (mirror w) (slice F) id = -rewardMean w (slice F) id := by
  rw [rewardMean_mirror hc hp]
  simp only [rewardMean, posteriorMean, mirror, id_eq, neg_mul, integral_neg, neg_div]

theorem rewardMean_mirror_even (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (he : ∀ x, g (-x) = g x) (w : ℝ → ℝ) :
    rewardMean (mirror w) (slice F) g = rewardMean w (slice F) g := by
  rw [rewardMean_mirror hc hp, show mirror g = g from funext he]

/-- A density whose average with its mirror is one. -/
def FlatEven (w : ℝ → ℝ) := ∀ x, w x + w (-x) = 2

namespace FlatEven
variable (h : FlatEven w)
include h

theorem even_mean (hw : Continuous w) (hc : Continuous F)
    (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
    latentMean F (fun x => g x * w x) = latentMean F g := by
  let f := fun x => g x * w x
  have hf : Continuous f := hg.mul hw
  have hm : Continuous (mirror f) := hf.comp continuous_neg
  have hh : latentMean F (fun x => f x + mirror f x) =
      latentMean F f + latentMean F (mirror f) := by
    rw [latentMean_eq, latentMean_eq, latentMean_eq, directMean_add (continuous_slice hc) hf hm]
  have ha : (fun x => f x + mirror f x) = fun x => 2 * g x := by
    ext x
    rw [mirror]
    unfold f
    rw [he, ← mul_add, h, mul_comm]
  rw [ha, latentMean_reflect F f, latentMean_eq, directMean_mul] at hh
  rw [← latentMean_eq] at hh
  change latentMean F f = _
  linarith only [hh]

theorem mass (hw : Continuous w) (hc : Continuous F) (hp : ∀ x, 0 < F x) :
    latentMean F w = 1 := by
  have he := h.even_mean hw hc (g := fun _ => 1) continuous_const (fun _ => rfl)
  simp only [one_mul, latentMean_eq,
    directMean_const (continuous_slice hc) (slice_positive hc hp)] at he
  rwa [latentMean_eq]

theorem evidence (hw : Continuous w) (hc : Continuous F) (hp : ∀ x, 0 < F x) :
    latent F w = latent F 1 :=
  (div_eq_one_iff_eq (latent_pos hc hp).ne').mp (h.mass hw hc hp)

theorem reward_even (hw : Continuous w) (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (hg : Continuous g) (he : ∀ x, g (-x) = g x) :
    rewardMean w (slice F) g = latentMean F g := by
  rw [rewardMean_latent hc hp, h.mass hw hc hp, div_one, h.even_mean hw hc hg he]

theorem signed_value (hw : Continuous w) (hc : Continuous F) (hp : ∀ x, 0 < F x) :
    2 * factor F * rewardMean w (slice F) id =
      imbalance w - directMean F (fiberPrimitive w) := by
  rw [rewardMean_latent hc hp, h.mass hw hc hp, div_one, imbalance, ← fiberPrimitive_eq hw]
  exact fiber_posterior hc hp hw

end FlatEven

theorem FlatEven.mirrored (hf : FlatEven w) : FlatEven (mirror w) := by
  intro x
  rw [mirror, mirror, neg_neg, add_comm, hf]

theorem FlatEven.normalized (hf : FlatEven w) (hw : Continuous w) :
    (∫ x in unitInterval, w x) / 2 = 1 := by
  have hn : Continuous (fun x => w (-x)) := hw.comp continuous_neg
  have hh : (∫ x in unitInterval, w x + w (-x)) = 4 := by
    rw [show (fun x => w x + w (-x)) = (fun _ => 2) from funext hf,
      unitInterval, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  rw [integral_add hw.integrableOn_Icc hn.integrableOn_Icc, unit_reflect] at hh
  linarith only [hh]

end Rati.SLT.ProductModel
