/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelLikelihoodTest

/-! # Quadratic growth and exponential decay

One lower bound on triangular discrimination and one upper
bound on information at the reference control all mixture
weights. No comparison between the sample sizes is required.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y : W}
    [TopologicalSpace W] {M : Mixtures W} {t u : ℝ}
    [DecidableEq I] {B k L : ℝ}

theorem panel_growth (N : I → ℕ) (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (ht : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1 / 2) :
    let D := fun w => klDiv (joint N p (M.mix x y w)) (joint N p x)
    D u - D t ∈ Icc (separation N p x y / 4 * (u ^ 2 - t ^ 2))
      (2 * panelInfo N p x y * (u ^ 2 - t ^ 2)) := by
  let m := (t + u) / 2
  have hm : t ≤ m := by unfold m; linarith
  have hm' : m ≤ u := by unfold m; linarith
  have h₁ := (panel_kl N h hx hy ht hm (hm'.trans hu)).1
  have h₂ := (panel_kl N h hx hy (ht.trans hm) hm' hu).1
  have h₃ := (panel_kl N h hx hy ht htu hu).2
  have hn := mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg ht (separation_nonneg N p x y))
  have hp : 0 ≤ panelInfo N p x y := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ =>
      div_nonneg (sq_nonneg _) (hx i a).le)
  dsimp only
  constructor
  · unfold m at h₁ h₂ hn
    linarith only [h₁, h₂, hn]
  linarith only [h₃, mul_nonneg (mul_nonneg (sub_nonneg.mpr htu) ht) hp]

def tiltSize (k L : ℝ) := min (1 / 2) (k / (8 * L))

theorem tiltSize_pos (hk : 0 < k) (hl : 0 < L) : 0 < tiltSize k L := by
  unfold tiltSize
  positivity

theorem panel_decay (N : I → ℕ) (h : AffineLaws M p) (hx : ∀ i a, 0 < p i x a)
    (hy : ∀ i a, 0 < p i y a) (ht : t ∈ Ioc (0 : ℝ) (1 / 2)) (htu : t ≤ u) (hu : u ≤ 1)
    (hb : 0 ≤ B) (hk : 0 < k) (hl : 0 < L)
    (h₁ : k * B ≤ separation N p x y) (h₂ : panelInfo N p x y ≤ L * B) :
    let Q := joint N p (M.mix x y t)
    let P := joint N p x
    ∃ v ≥ (0 : ℝ), (joint N p (M.mix x y u)).expect
      (fun w => exp (v * (klDiv Q P - logRatio P Q w))) ≤
        exp (-(tiltSize k L * k / 2 * B) * (u - t) ^ 2) := by
  let a := tiltSize k L
  have ha : 0 < a := tiltSize_pos hk hl
  have he : a * (8 * L) ≤ k := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let s := a * (u - t)
  have hs : s ∈ Icc (0 : ℝ) (1 / 2) := ⟨mul_nonneg ha.le (sub_nonneg.mpr htu),
    (mul_le_of_le_one_right ha.le (by linarith [ht.1])).trans (min_le_left _ _)⟩
  refine ⟨s / t, div_nonneg hs.1 ht.1.le,
    (panel_log_moment N h hx hy ht hs htu hu).trans (exp_le_exp.mpr ?_)⟩
  have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg s)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sub_nonneg.mpr htu) hs.1)
  have h₅ := mul_le_mul_of_nonneg_right he (mul_nonneg (mul_nonneg ha.le hb)
    (sq_nonneg (u - t)))
  change _ ≤ -(a * k / 2 * B) * (u - t) ^ 2
  unfold s at h₃ h₄ ⊢
  linarith only [h₃, h₄, h₅]

end Rati.SLT.Switch
