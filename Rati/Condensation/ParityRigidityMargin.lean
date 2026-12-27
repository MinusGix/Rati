/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderSupport

/-!
# A strict margin for the two marginal divergences

At an extremal posterior the largest ratio of the sum of
marginal quadratic forms to the joint form is one plus its
correlation. The supporting price times that ratio is below one.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Rigidity
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order

private def auxiliary (u : ℝ) :=
  4 * u * log u - (3*u - 1) * log (2*u - 1)

private def first (u : ℝ) :=
  4 * log u - 3 * log (2*u - 1) + 2*(u-1)/(2*u-1)

private theorem aux_deriv (u : ℝ) (h : 1 ≤ u) : HasDerivAt auxiliary (first u) u := by
  have a : 0 < u := by linarith only [h]
  have b : 0 < 2*u-1 := by linarith only [h]
  have z := hasDerivAt_id' u
  have l := ((z.const_mul 2).sub_const 1).log b.ne'
  unfold auxiliary
  convert! ((z.const_mul 4).mul (hasDerivAt_log a.ne')).sub
    (((z.const_mul 3).sub_const 1).mul l) using 1
  unfold first
  field_simp
  ring

private theorem first_deriv (u : ℝ) (h : 1 ≤ u) :
    HasDerivAt first (4 * (u-1)^2 / (u * (2*u-1)^2)) u := by
  have a : 0 < u := by linarith only [h]
  have b : 0 < 2*u-1 := by linarith only [h]
  have z := hasDerivAt_id' u
  have l := (z.const_mul 2).sub_const 1
  unfold first
  convert! (((hasDerivAt_log a.ne').const_mul 4).sub ((l.log b.ne').const_mul 3)).add
    (((z.sub_const 1).const_mul 2).div l b.ne') using 1
  have : u*2-1 ≠ 0 := by linarith only [b]
  field_simp
  ring

theorem logs {u : ℝ} (h : 1 < u) : (3*u-1) * log (2*u-1) < 4*u * log u := by
  have f : StrictMonoOn first (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x e =>
      (first_deriv x e).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro x e
    have k : 1 < x := e
    rw [(first_deriv x k.le).deriv]
    have : 0 < x := by linarith only [k]
    have : 0 < x-1 := sub_pos.mpr k
    have : 0 < 2*x-1 := by linarith only [k]
    positivity
  have g : StrictMonoOn auxiliary (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x e =>
      (aux_deriv x e).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro x e
    have k : 1 < x := e
    rw [(aux_deriv x k.le).deriv]
    exact (show 0 = first 1 by norm_num [first]).trans_lt
      (f (mem_Ici.mpr le_rfl) (mem_Ici.mpr k.le) k)
  have k := g (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  rw [show auxiliary 1 = 0 by norm_num [auxiliary]] at k
  exact sub_pos.mp k

variable (p : Noise)

def ratio := (3 - 4 * p.p) / (2 * (1 - p.p))

theorem ratio_pos : 0 < ratio p :=
  div_pos (by linarith only [p.small]) (by linarith only [p.small])

theorem margin : price p * ratio p < 1 := by
  have a := odds_gt p
  have b := logs a
  have v := zero_lt_one.trans a
  have y := log_pos a
  have h : ratio p = (3 * odds p - 1) / (2 * odds p) := by
    unfold ratio odds
    have := p.pos
    have : 0 < 1 - p.p := by linarith only [p.small]
    field_simp
    ring
  rw [price,h,div_mul_div_comm,div_lt_one (by positivity)]
  linarith only [b]

def radius := (1 - price p * ratio p) / 4

theorem radius_mem : radius p ∈ Ioo (0 : ℝ) 1 := by
  unfold radius
  exact ⟨by linarith only [margin p],by linarith only [mul_pos (price_pos p) (ratio_pos p)]⟩

theorem margin_at_radius :
    price p * ratio p * (1 + radius p) ≤ (1 - radius p)^2 := by
  have v := mul_le_of_le_one_left (radius_mem p).1.le (margin p).le
  unfold radius at v ⊢
  linarith only [v,margin p,sq_nonneg ((1 - price p * ratio p) / 4)]

end Rati.Condensation.NoisyParity.Words.Rigidity
