/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicFlip

/-!
# The two possible best binary decisions

Either use a breakpoint of the flip with the largest affordable
scale or put the entire budget at the edge of the prior band.
Both can be implemented using just two actions.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState

variable (n : Noise) {u v : ℝ} (hu : u ∈ Icc 0 (1 / 2 : ℝ))
    (hv : v ∈ Icc 0 (1 / 2 : ℝ))

def charge (u : ℝ) := 1 + 2 * (room n - span n * u)

def edgeValue (u v : ℝ) := span n * u - 2 * v * room n

theorem charge_one (u : ℝ) : 1 ≤ charge n u ↔ span n * u ≤ room n := by
  unfold charge
  constructor <;> intro h <;> linarith only [h]

theorem cut_value :
    advantage n u v / max 1 (charge n u) ∈ values n Bool (noisy n hu) (missing n hv) := by
  have t := (crossover_mem (flip_range n) hu)
  have q : netFlip n u ≤ 1 - netFlip n u := by unfold netFlip; linarith only [t.2]
  have r : 2 * (1 - n.p) * (1 - netFlip n u) ≤ max 1 (charge n u) :=
    (cross_cap n u).trans_le (le_max_right _ _)
  have b := scaled n (noisy_available n hu) (missing_available n hv) (t := netFlip n u)
    ⟨t.1,t.2.trans (by norm_num)⟩ (le_max_left _ _)
    ((mul_le_mul_of_nonneg_left q (mul_nonneg zero_le_two (mass_pos n).le)).trans r) r
  rw [noisy_diagonal,missing_diagonal,netFlip,left_peak,scaled_peak] at b
  exact b

theorem band_point {t : ℝ} (h : span n * u ≤ room n)
    (l : (1 - n.p) * t ∈ Icc (1 / 2 - n.p) (1 / 2 : ℝ)) :
    t ∈ Icc (netFlip n u) (1 - netFlip n u) := by
  unfold room at h
  constructor <;> apply le_of_mul_le_mul_left _ (mass_pos n) <;>
    linarith only [l.1,l.2,cross_eq n u,h]

theorem interior {t : ℝ} (h : span n * u ≤ room n)
    (l : (1 - n.p) * t ∈ Icc (1 / 2 - n.p) (1 / 2 : ℝ)) :
    (1 - n.p) * gap (flipped (flip_range n) hu) (erased (flip_range n) hv) t =
      span n * u - 2 * v * ((1 - n.p) * min t (1 - t) - n.p / 2) := by
  rw [middle_gap _ _ _ (band_point n h l),mul_sub,mul_sub,half_flip,← netFlip,cross_eq]
  linarith only [congrArg (v * ·) (half_flip n)]

theorem band_bound {t : ℝ} (h : span n * u ≤ room n)
    (l : (1 - n.p) * t ∈ Icc (1 / 2 - n.p) (1 / 2 : ℝ)) :
    (1 - n.p) * gap (flipped (flip_range n) hu) (erased (flip_range n) hv) t ≤
      edgeValue n u v := by
  rw [interior n hu hv h l,edgeValue]
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg zero_le_two hv.1)
  rw [mul_min_of_nonneg _ _ (mass_pos n).le,room,le_sub_iff_add_le]
  exact le_min (by linarith only [l.1]) (by linarith only [l.2])

theorem edge_value (h : span n * u ≤ room n) :
    edgeValue n u v ∈ values n Bool (noisy n hu) (missing n hv) := by
  let t := (1 / 2 - n.p) / (1 - n.p)
  have d : (1 - n.p) * t = 1 / 2 - n.p := mul_div_cancel₀ _ (mass_pos n).ne'
  have b : t ≤ 1 / 2 := by
    apply le_of_mul_le_mul_left _ (mass_pos n)
    linarith only [d,n.pos]
  have l : (1 - n.p) * t ∈ Icc (1 / 2 - n.p) (1 / 2 : ℝ) :=
    ⟨d.ge,d.trans_le (sub_le_self _ n.pos.le)⟩
  have f := guess_mem n (noisy_available n hu) (missing_available n hv)
    (t := t) ⟨div_nonneg (by linarith only [n.small]) (mass_pos n).le,b.trans (by norm_num)⟩
    (mass_pos n).le le_rfl l.2 (by linarith only [d])
  rw [noisy_diagonal,missing_diagonal,interior n hu hv h l,
    min_eq_left (by linarith only [b] : t ≤ 1 - t),d] at f
  rwa [edgeValue,room,show (1 - 3 * n.p) / 2 = 1 / 2 - n.p - n.p / 2 by ring]

end Rati.Condensation.NoisyParity.Words.Public
