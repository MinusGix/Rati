/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Stability of a family of strictly concave gain curves

The parameter and target share can both vary. Compactness gives
uniform control even when neither one has a limit.
-/

noncomputable section
namespace Rati.Learning
open Set Filter
open scoped Topology

variable {F : ℝ → ℝ → ℝ} {x y b z ε : ℝ}

/-- Parameter first, retained share second. -/
structure GainFamily (F : ℝ → ℝ → ℝ) : Prop where
  continuous : Continuous (fun t : ℝ × ℝ => F t.1 t.2)
  strict : ∀ z ∈ Icc (0 : ℝ) 1, StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (F z)
  left : ∀ z ∈ Icc (0 : ℝ) 1, F z 0 = 0
  right : ∀ z ∈ Icc (0 : ℝ) 1, F z 1 = 0

def bestShare (f : ℝ → ℝ) := Classical.epsilon fun b =>
  b ∈ Icc (0 : ℝ) 1 ∧ IsMaxOn f (Icc (0 : ℝ) 1) b

def bestGain (f : ℝ → ℝ) := f (bestShare f)

namespace GainFamily

variable (h : GainFamily F)
include h

theorem uniform (he : 0 < ε) :
    ∃ δ > 0, ∀ i ∈ Icc (0 : ℝ) 1, ∀ j ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        |i - j| < δ → |u - v| < δ → |F i u - F j v| < ε := by
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      h.continuous.continuousOn) ε he
  refine ⟨_, hd, fun i hi j hj u hv v hw h₁ h₂ => ?_⟩
  rw [← Real.dist_eq]
  apply hu (i, u) ⟨hi, hv⟩ (j, v) ⟨hj, hw⟩
  exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq])

theorem best (z : ℝ) : bestShare (F z) ∈ Icc (0 : ℝ) 1 ∧
    IsMaxOn (F z) (Icc (0 : ℝ) 1) (bestShare (F z)) := by
  have hc : Continuous (F z) := h.continuous.comp (continuous_const.prodMk continuous_id)
  exact Classical.epsilon_spec (isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hc.continuousOn)

theorem midpoint (hz : z ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hne : x ≠ y) :
    F z x + F z y < 2 * F z ((x + y) / 2) := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hj := (h.strict z hz).2 hx hy hne hh hh (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * x + 1 / 2 * y = (x + y) / 2 by ring] at hj
  linarith only [hj]

theorem best_eq (hz : z ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hm : IsMaxOn (F z) (Icc (0 : ℝ) 1) b) : bestShare (F z) = b := by
  obtain ⟨hs, ht⟩ := h.best z
  by_contra hne
  have hw : (bestShare (F z) + b) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith only [hs.1, hs.2, hb.1, hb.2]
  exact (h.midpoint hz hs hb hne).not_ge (by rw [two_mul]; exact add_le_add (ht hw) (hm hw))

/-- A common modulus of strict concavity allowing error in the midpoint. -/
theorem close_of_midpoint (he : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ∀ b ∈ Icc (0 : ℝ) 1, |x + y - 2 * b| ≤ δ →
        2 * F z b ≤ F z x + F z y + δ → |x - y| < ε := by
  let I := Icc (0 : ℝ) 1
  let C := (I ×ˢ I ×ˢ I ×ˢ I) ∩
    {t : ℝ × ℝ × ℝ × ℝ | ε ≤ |t.2.1 - t.2.2.1|}
  have hc : IsCompact C :=
    (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).inter_right
      (isClosed_le continuous_const (by fun_prop))
  by_cases hn : C.Nonempty
  · let φ (t : ℝ × ℝ × ℝ × ℝ) := max |t.2.1 + t.2.2.1 - 2 * t.2.2.2|
      (2 * F t.1 t.2.2.2 - (F t.1 t.2.1 + F t.1 t.2.2.1))
    have hφ : Continuous φ :=
      (by fun_prop : Continuous (fun t : ℝ × ℝ × ℝ × ℝ =>
        |t.2.1 + t.2.2.1 - 2 * t.2.2.2|)).max
        ((continuous_const.mul (h.continuous.comp
          (continuous_fst.prodMk (continuous_snd.snd.snd)))).sub
          ((h.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).add
            (h.continuous.comp (continuous_fst.prodMk continuous_snd.snd.fst))))
    obtain ⟨⟨z, x, y, b⟩, ⟨⟨hz, hx, hy, _⟩, hxy⟩, hm⟩ := hc.exists_isMinOn hn hφ.continuousOn
    have hp : 0 < φ (z, x, y, b) := by
      by_contra! hl
      obtain ⟨h₁, h₂⟩ := max_le_iff.mp hl
      have hb : x + y - 2 * b = 0 := abs_nonpos_iff.mp h₁
      have hne : x ≠ y := sub_ne_zero.mp (abs_pos.mp (he.trans_le hxy))
      have hj := h.midpoint hz hx hy hne
      rw [show (x + y) / 2 = b by linarith only [hb]] at hj
      exact hj.not_ge (sub_nonpos.mp h₂)
    refine ⟨_, half_pos hp, fun k hk u hu v hv w hw hs ht => ?_⟩
    by_contra! hne
    have hle := hm (show (k, u, v, w) ∈ C from ⟨⟨hk, hu, hv, hw⟩, hne⟩)
    exact (not_le.mpr (half_lt_self hp)) (hle.trans (max_le hs (sub_le_iff_le_add'.mpr ht)))
  exact ⟨1, zero_lt_one, fun k hk x hx y hy b hb _ _ =>
    lt_of_not_ge fun hn' => hn ⟨(k, x, y, b), ⟨hk, hx, hy, hb⟩, hn'⟩⟩

theorem close_of_best (he : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      bestGain (F z) ≤ F z b + δ → |b - bestShare (F z)| < ε := by
  obtain ⟨δ, hd, hm⟩ := h.close_of_midpoint he
  refine ⟨_, hd, fun k hk u hu hl => ?_⟩
  obtain ⟨hs, ht⟩ := h.best k
  have hw : (u + bestShare (F k)) / 2 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith only [hs.1, hs.2, hu.1, hu.2]
  refine hm k hk u hu _ hs _ hw ?_ ?_
  · rw [mul_div_cancel₀ _ two_ne_zero, sub_self, abs_zero]
    exact hd.le
  rw [two_mul, add_right_comm (F k u)]
  exact add_le_add ((ht hw).trans hl) (ht hw)

theorem continuous_bestShare :
    ContinuousOn (fun z => bestShare (F z)) (Icc (0 : ℝ) 1) := by
  apply UniformContinuousOn.continuousOn
  refine Metric.uniformContinuousOn_iff.mpr fun ε he => ?_
  obtain ⟨δ, hd, hm⟩ := h.close_of_best he
  obtain ⟨r, hr, hu⟩ := h.uniform (half_pos hd)
  refine ⟨_, hr, fun i hi j hj hij => ?_⟩
  rw [Real.dist_eq] at hij ⊢
  obtain ⟨h₁, h₂⟩ := h.best i
  obtain ⟨h₃, _⟩ := h.best j
  have h₄ : F i (bestShare (F j)) ≤ F i (bestShare (F i)) := h₂ h₃
  apply hm j hj _ h₁
  have hl := abs_lt.mp (hu i hi j hj _ h₁ _ h₁ hij (by simpa using hr))
  have ht := abs_lt.mp (hu i hi j hj _ h₃ _ h₃ hij (by simpa using hr))
  unfold bestGain
  linarith only [hl.2, ht.1, h₄]

theorem continuous_bestGain :
    ContinuousOn (fun z => bestGain (F z)) (Icc (0 : ℝ) 1) :=
  h.continuous.comp_continuousOn (continuousOn_id.prodMk h.continuous_bestShare)

theorem bestGain_pos (hz : z ∈ Icc (0 : ℝ) 1) : 0 < bestGain (F z) := by
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hh := h.midpoint hz h₀ h₁ zero_ne_one
  rw [h.left z hz, h.right z hz, zero_add] at hh
  exact (pos_of_mul_pos_right hh zero_le_two).trans_le ((h.best z).2
    (show ((0 : ℝ) + 1) / 2 ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num))

theorem bestShare_mem (hz : z ∈ Icc (0 : ℝ) 1) : bestShare (F z) ∈ Ioo (0 : ℝ) 1 := by
  have hp := (h.bestGain_pos hz).ne'
  unfold bestGain at hp
  obtain ⟨hl, hr⟩ := (h.best z).1
  exact ⟨hl.lt_of_ne fun he => hp (he ▸ h.left z hz),
    hr.lt_of_ne fun he => hp (he.symm ▸ h.right z hz)⟩

theorem lower_bound : ∃ c > 0, ∀ z ∈ Icc (0 : ℝ) 1, c ≤ bestGain (F z) := by
  obtain ⟨z, hz, hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) h.continuous_bestGain
  exact ⟨_, h.bestGain_pos hz, fun _ hi => hm hi⟩

end GainFamily
end Rati.Learning
