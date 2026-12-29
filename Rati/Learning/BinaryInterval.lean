/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryMidpoint

/-!
# An interval of hidden biases requires just two comparisons

The family can contain either, both, or neither of the endpoints.
Every interior point is the midpoint of two distinct attainable
biases, so an inequality on pairs extends to the full interval.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

variable {A Θ : Type*} [Fintype A] {K : Channel Bool A ℝ} {U : Channel Θ Bool ℝ}
  {s a b c : ℝ}

structure BiasRange (U : Channel Θ Bool ℝ) (a b : ℝ) : Prop where
  lo : 0 ≤ a
  hi : b ≤ 1
  lt : a < b
  inside : ∀ x, U x true ∈ Icc a b
  covers : ∀ t ∈ Ioo a b, ∃ x, U x true = t

namespace BiasRange

variable (h : BiasRange U a b)
include h

theorem nonempty : Nonempty Θ := by
  obtain ⟨t,ht,ht'⟩ := exists_between h.lt
  obtain ⟨x,_⟩ := h.covers t ⟨ht,ht'⟩
  exact ⟨x⟩

theorem around {t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ x y, U x true ≠ U y true ∧ (U x true + U y true) / 2 = t := by
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hr'
  obtain ⟨x,hx⟩ := h.covers (t-r) ⟨by linarith,by linarith only [ht.2,hr]⟩
  obtain ⟨y,hy⟩ := h.covers (t+r) ⟨by linarith only [ht.1,hr],by linarith⟩
  exact ⟨x,y,ne_of_lt (by linarith only [hx,hy,hr]),by linarith only [hx,hy]⟩

theorem blend (x y : Θ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ z, U z true = (1-s)*U x true + s*U y true := by
  rcases hs.1.eq_or_lt with he|hl
  · exact ⟨x,by rw [← he];ring⟩
  rcases hs.2.eq_or_lt with he|hu
  · exact ⟨y,by rw [he];ring⟩
  rcases eq_or_ne (U x true) (U y true) with he|he
  · exact ⟨y,by rw [he];ring⟩
  apply h.covers
  have hp := sub_pos.mpr hu
  obtain ⟨hx,hx'⟩ := h.inside x
  obtain ⟨hy,hy'⟩ := h.inside y
  rcases he.lt_or_gt with h'|h'
  · constructor
    · linarith only [hx,mul_lt_mul_of_pos_left h' hl]
    linarith only [hy',mul_lt_mul_of_pos_left h' hp]
  constructor
  · linarith only [hy,mul_lt_mul_of_pos_left h' hp]
  linarith only [hx',mul_lt_mul_of_pos_left h' hl]

theorem affine (K : Channel Bool A ℝ) : JointlyAffine (K.comp U) U := by
  intro x y t ht
  obtain ⟨z,hz⟩ := h.blend x y ht
  refine ⟨z,fun i => ?_,fun j => ?_⟩
  · simp only [← row_at,row,hz]
    ring
  cases j
  · rw [complement,complement,complement,hz]
    ring
  exact hz

theorem comparison_iff (hc : 0 ≤ c) :
    Comparison (K.comp U) U c ↔ 1 ≤ c * min (fraction K a) (fraction K b) := by
  constructor
  · intro hd
    have hu (t) (ht : t ∈ Ioo a b) : 1 ≤ c * fraction K t := by
      obtain ⟨x,y,hne,he⟩ := h.around ht
      have hxy := hd x y
      rw [discrimination,he,mul_left_comm] at hxy
      exact (mul_le_mul_iff_right₀ (raw_pos U hne)).mp (by rwa [mul_one])
    have hcl := closure_Ioo h.lt.ne
    have hk : ContinuousOn (fraction K) (closure (Ioo a b)) := by
      rw [hcl]
      exact (fraction_continuous K).mono (Icc_subset_Icc h.lo h.hi)
    have hs : IsClosed {v | (1:ℝ) ≤ c * v} :=
      isClosed_le continuous_const (continuous_const.mul continuous_id)
    have he (t) (ht : t ∈ Icc a b) : 1 ≤ c * fraction K t := by
      refine closure_minimal ?_ hs (hk.image_closure ⟨t,hcl.symm ▸ ht,rfl⟩)
      rintro _ ⟨z,hz,rfl⟩
      exact hu z hz
    rcases le_total (fraction K a) (fraction K b) with hl|hl
    · rw [min_eq_left hl]; exact he a ⟨le_rfl,h.lt.le⟩
    rw [min_eq_right hl]
    exact he b ⟨h.lt.le,le_rfl⟩
  intro hl x y
  have ht : (U x true+U y true)/2 ∈ Icc a b := by
    obtain ⟨hx,hx'⟩ := h.inside x
    obtain ⟨hy,hy'⟩ := h.inside y
    constructor <;> linarith
  rw [discrimination,mul_left_comm]
  exact le_mul_of_one_le_right (triangular_nonneg _ _)
    (hl.trans (mul_le_mul_of_nonneg_left (endpoint_min K h.lo h.hi h.lt ht) hc))

end BiasRange

end Rati.Learning.SampleConversion.BinarySource
