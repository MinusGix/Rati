/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSlope

/-!
# Comparing nearby flags with the exact pin

Choose a singleton price on either side of its approximation, according
to the sign of the displacement from the pin. The resulting comparison
has no additive error, even for infinitesimally small displacements.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {α β x y t : ℝ}

theorem VeryHigh.first_small (h : VeryHigh n) (root : Pinned n t) :
    firstMark n t ≤ 4 * scale n := by
  have r := (scale_mem n).1
  have pos : 0 < 3/2 * scale n := by positivity
  have b := (entropy_bounds (x := 3/2*scale n) ⟨pos.le,by linarith [h.small]⟩).1
  rw [envelope_eq,log_mul (by norm_num) r.ne'] at b
  have e : information n ≤ binEntropy (3/2*scale n) := by
    rw [info_depth]
    have a := mul_le_mul_of_nonneg_right h.deep r.le
    unfold depth at *
    linarith only [b,r,a,mul_le_mul_of_nonneg_right h.small r.le,
      mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)) r.le]
  have step {f : ℝ} (hf : f ∈ Icc (3/8 : ℝ) 1) :
      information n ≤ binEntropy (f*(4*scale n)) := by
    have lo : 3/2 * scale n ≤ f*(4*scale n) := by
      linarith only [mul_le_mul_of_nonneg_right hf.1 r.le]
    have hi : f*(4*scale n) ≤ 2⁻¹ := by
      linarith only [mul_le_mul_of_nonneg_right hf.2 r.le,h.small]
    exact e.trans (binEntropy_strictMonoOn.monotoneOn ⟨pos.le,lo.trans hi⟩
      ⟨pos.le.trans lo,hi⟩ lo)
  have a := h.weak
  unfold corr at a
  have p := step (show n.p ∈ Icc (3/8 : ℝ) 1 from ⟨by linarith,by linarith [n.small]⟩)
  have d := step (show 1-n.p ∈ Icc (3/8 : ℝ) 1 from
    ⟨by linarith [n.small],by linarith [n.pos]⟩)
  have i : t ≤ information n := by
    have u := root.lower (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (0:ℝ) ∈ Icc 0 1)
    simpa [Priority.cost,Priority.left,side,joint,entropy,second,information,
      (sub_nonneg.mpr (binEntropy_le_log_two (p := n.p)))] using u
  rw [firstMark,fill_le_iff n root.1 zero_lt_one ⟨by positivity,by linarith [h.small]⟩,
    left_zero,side]
  linarith only [p,d,i]

private theorem select (n : Noise) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (v : ℝ) (f : ℝ → ℝ → ℝ)
    (control : ∀ a, Priced n a → |f a u - (a * depth n - information n)| ≤ price n / 16) :
    ∃ a, Priced n a ∧ Outward (f a) v u := by
  have d := (depth_pos n).ne'
  have p := price_pos n
  rcases le_total u v with e | e
  · let a := (information n - price n / 16) / depth n
    have eq : a * depth n - information n = -(price n / 16) := by
      unfold a
      rw [div_mul_cancel₀ _ d]
      ring
    have ok : Priced n a := by rw [Priced,eq,abs_neg,abs_of_pos (by positivity)]
    refine ⟨a,ok,Or.inl ⟨_,hu,le_rfl,e,?_⟩⟩
    linarith only [(abs_le.mp (control a ok)).2,eq]
  · let a := (information n + price n / 16) / depth n
    have eq : a * depth n - information n = price n / 16 := by
      unfold a
      rw [div_mul_cancel₀ _ d]
      ring
    have ok : Priced n a := by rw [Priced,eq,abs_of_pos (by positivity)]
    refine ⟨a,ok,Or.inr ⟨_,hu,le_rfl,e,?_⟩⟩
    linarith only [(abs_le.mp (control a ok)).1,eq]

theorem prices (h : VeryHigh n) (root : Pinned n t) (hx : Close n x) (hy : Close n y) :
    ∃ α β, Priced n α ∧ Priced n β ∧
      0 ≤ joint n.p (2*x) (2*y) - t + α * (Priority.left n.p (2*x) (2*y) - t) +
        β * (side n.p (2*x) - t) := by
  obtain ⟨qp,qr,r1⟩ := root.biases
  obtain ⟨α,a,r⟩ := select n (hy.mark h) (secondMark n t)
    (fun a => slopeR n a (firstMark n t))
    (fun _ ha => approx_right h ha ⟨qp,qr.trans r1⟩ (h.first_small root) hy)
  obtain ⟨β,b,l⟩ := select n (hx.mark h) (firstMark n t) (fun b q => slopeQ n α b q (2*y))
    (fun _ hb => approx_left h a hb hx hy)
  exact ⟨α,β,a,b,root.weighted_lower (a.pos h).le (b.pos h).le (hx.mark h) (hy.mark h) l r⟩

namespace Priced
variable (a : Priced n α) (h : VeryHigh n)
include a h

theorem charge (hx : Close n x) :
    |α * unitCost n x - price n * center n| ≤ price n / 8 := by
  have b := a.pos h
  have e := abs_le.mp (hx.unit_bound h)
  have c := center_mem h
  have q : 0 ≤ center n := (depth_pos n).le.trans c.1
  have u : |(α - price n) * center n| ≤ 5 * price n / 64 := by
    apply le_of_mul_le_mul_right _ (depth_pos n)
    have eq : |α - price n| * depth n = |α * depth n - information n| := by
      nth_rw 1 [← abs_of_pos (depth_pos n)]
      rw [← abs_mul,sub_mul,price_depth]
    rw [abs_mul,abs_of_nonneg q,mul_right_comm,eq]
    linarith only [mul_le_mul_of_nonneg_right a q,
      mul_le_mul_of_nonneg_left c.2 (price_pos n).le,price_depth n]
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left e.1 b.le,
    mul_le_mul_of_nonneg_left e.2 b.le,(abs_le.mp u).1,(abs_le.mp u).2,(a.range h).2,
    price_pos n]

theorem charge_mem (hx : Close n x) :
    α * unitCost n x ∈ Icc (price n) (3 * information n) := by
  obtain ⟨l,u⟩ := abs_le.mp (a.charge h hx)
  have p := (price_pos n).le
  constructor <;> linarith only [l,u,price_depth n,p,mul_le_mul_of_nonneg_left h.deep p,
    mul_le_mul_of_nonneg_left (center_mem h).1 p,mul_le_mul_of_nonneg_left (center_mem h).2 p]

end Priced

end Rati.Condensation.NoisyParity.Masks.Weak
