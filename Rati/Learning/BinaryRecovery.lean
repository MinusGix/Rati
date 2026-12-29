/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryMissing

/-!
# Complete cost of recovering a hidden bit stream

The measurement channel is fixed. The hidden bias runs over a
nontrivial interval. All count schedules are covered, including
sequences with no limiting input ratio.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

variable {A Θ : Type*} [Fintype A] {K : Channel Bool A ℝ} {U : Channel Θ Bool ℝ}
    {a b s t : ℝ} {M N : ℕ → ℕ}

theorem fraction_half_pos (hn : K false ≠ K true) : 0 < fraction K (1 / 2) := by
  rw [fraction_half]
  exact half_pos (lt_of_not_ge fun hh =>
    hn (same_of_comparison (L:=K) (x:=false) (y:=true) hh))

theorem positive_mix (hn : K false ≠ K true) (hs : s ∈ Ioc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ fraction K a) :
    0 < fraction K ((1-s)*a+s*(1/2)) :=
  lt_of_lt_of_le (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hp)
    (mul_pos hs.1 (fraction_half_pos hn)))
      (fraction_mix K ha ⟨by norm_num,by norm_num⟩ ⟨hs.1.le,hs.2⟩)

theorem interior_pos (hn : K false ≠ K true) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < fraction K t := by
  rcases le_total t (1/2) with h|h
  · have h₀ : 0 ≤ fraction K 0 := by rw [fraction_zero];exact certified_nonneg _ _
    have hu := positive_mix hn (s:=2*t) ⟨by linarith only [ht.1],by linarith only [h]⟩
      ⟨le_rfl,zero_le_one⟩ h₀
    rwa [show (1-2*t)*0+2*t*(1/2) = t by ring] at hu
  have h₁ : 0 ≤ fraction K 1 := by rw [fraction_one];exact certified_nonneg _ _
  have hu := positive_mix hn (s:=2*(1-t)) ⟨by linarith only [ht.2],by linarith only [h]⟩
    ⟨zero_le_one,le_rfl⟩ h₁
  rwa [show (1-2*(1-t))*1+2*(1-t)*(1/2) = t by ring] at hu

theorem distinguished (hd : K false ≠ K true) (U : Channel Θ Bool ℝ) {x y : Θ}
    (he : K.comp U x = K.comp U y) : U x true = U y true := by
  by_contra hn
  have hp := mul_pos (raw_pos U hn) (interior_pos hd (middle U hn))
  rw [← discrimination,he] at hp
  simp [triangular,term_self] at hp

namespace BiasRange

variable (h : BiasRange U a b)
include h

theorem necessary (hn : Tendsto N atTop atTop) (hv : Vanishing (K.comp U) U M N) :
    K false ≠ K true := by
  intro he
  obtain ⟨t,ht,ht'⟩ := exists_between h.lt
  obtain ⟨x,y,hh,_⟩ := h.around ⟨ht,ht'⟩
  have hm : K.comp U x = K.comp U y := by
    ext i
    simp only [← row_at,row,he]
    ring
  exact hh (by rw [hv.identifies hn hm])

theorem quadratic (hd : K false ≠ K true) (hn : Tendsto N atTop atTop)
    (hs : Superquadratic M N) : Vanishing (K.comp U) U M N := by
  have := h.nonempty
  obtain ⟨f,hf⟩ := identified_score (h.affine K) (fun _ _ => distinguished hd U)
  exact signed_sufficient f hf hn hs

theorem zero_case (h₀ : min (fraction K a) (fraction K b) ≤ 0)
    (hn : Tendsto N atTop atTop) (hv : Vanishing (K.comp U) U M N) : Superquadratic M N := by
  have hd := h.necessary hn hv
  rcases min_le_iff.mp h₀ with hl | hu
  · have ha := h.lo.eq_or_lt.resolve_right fun ha =>
      hl.not_gt (interior_pos hd ⟨ha,h.lt.trans_le h.hi⟩)
    rw [← ha,fraction_zero] at hl
    apply missing K U true (hl.antisymm (certified_nonneg _ _)) (ha.trans_lt h.lt) _ hn hv
    intro t ht
    exact h.covers t ⟨ha.symm.trans_lt ht.1,ht.2⟩
  have hb := h.hi.eq_or_lt.resolve_right fun hb =>
    hu.not_gt (interior_pos hd ⟨h.lo.trans_lt h.lt,hb⟩)
  rw [hb,fraction_one] at hu
  apply missing K U false (hu.antisymm (certified_nonneg _ _))
    (sub_pos.mpr (h.lt.trans_eq hb)) _ hn hv
  intro t ht
  obtain ⟨x,hx⟩ := h.covers (1-t) ⟨by linarith only [ht.2],by linarith only [ht.1,hb]⟩
  exact ⟨x,by rw [complement,hx,sub_sub_cancel]⟩

/-- A constant measurement cannot work at any sample size.
Otherwise a zero endpoint fraction costs a superquadratic supply,
and a positive minimum gives an attainable linear rate. -/
theorem recovery (K : Channel Bool A ℝ) (hn : Tendsto N atTop atTop) :
    Vanishing (K.comp U) U M N ↔
      K false ≠ K true ∧
        if 0 < min (fraction K a) (fraction K b)
        then AtLeast M N (1 / min (fraction K a) (fraction K b))
        else Superquadratic M N := by
  split
  · rename_i hp
    exact ⟨fun hv => ⟨h.necessary hn hv,(h.sharp hp hn).mp hv⟩,
      fun ⟨_,hs⟩ => (h.sharp hp hn).mpr hs⟩
  rename_i hp
  exact ⟨fun hv => ⟨h.necessary hn hv,h.zero_case (le_of_not_gt hp) hn hv⟩,
    fun ⟨hd,hs⟩ => h.quadratic hd hn hs⟩

end BiasRange

end Rati.Learning.SampleConversion.BinarySource
