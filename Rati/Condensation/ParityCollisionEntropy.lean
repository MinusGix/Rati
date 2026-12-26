/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagLog

/-!
# Entropy cost of splitting a collision

Even if the labels on a row are unrestricted, no label of mass at most
one half can absorb the row's dominant atom. Apply a binary entropy
lower bound followed by a chord inequality with explicit remainder.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

/-- A collection of events totaling t, each carrying a label of conditional
probability at most one half, forces entropy at least h(t). -/
theorem entropy_floor {J S : Type} [Fintype J] (μ : Law J) (f : J → S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 2)) (cap : ∀ l, μ.mass f l ≤ 1 - t) :
    binEntropy t ≤ μ.H f := by
  classical
  by_cases heavy : ∃ l, 1/2 ≤ μ.mass f l
  · obtain ⟨l,h⟩ := heavy
    let b := fun j => decide (f j = l)
    have m : μ.mass b true = μ.mass f l := by simp [b,Law.mass]
    have step : μ.H b ≤ μ.H f := μ.H_mono (fun _ _ e => by simp [b,e])
    rw [μ.H_binary,m,← binEntropy_one_sub (μ.mass f l)] at step
    exact le_trans (binEntropy_strictMonoOn.monotoneOn ⟨ht.1,by linarith [ht.2]⟩
      ⟨by linarith [cap l,ht.1],by linarith⟩ (by linarith [cap l])) step
  push Not at heavy
  refine binEntropy_le_log_two.trans ?_
  rw [← μ.p.expect_const (log 2)]
  apply μ.p.expect_mono
  intro j
  have k := log_le_log (μ.mass_pos f j) (heavy (f j)).le
  rw [one_div,Real.log_inv] at k
  linarith

/-- Entropy is above its chord by at least t (1 - t/y). -/
theorem entropy_remainder {t y : ℝ} (hy : 0 < y) (hi : y ≤ 1)
    (ht : 0 ≤ t) (le : t ≤ y) :
    t * binEntropy y + t * (y - t) ≤ y * binEntropy t := by
  let a := t/y
  have ha : 0 ≤ a := div_nonneg ht hy.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hy).mpr le)
  have m : a*y = t := div_mul_cancel₀ _ hy.ne'
  have f := concaveOn_negMulLog.2 (mem_Ici.mpr (sub_nonneg.mpr hi)) (mem_Ici.mpr zero_le_one)
    ha hb (by ring)
  simp only [smul_eq_mul,mul_one,negMulLog_one,mul_zero,add_zero] at f
  rw [show a*(1-y)+(1-a) = 1-t by linarith only [m]] at f
  have g : a * (1-a) ≤ negMulLog a := by
    rcases ha.eq_or_lt with eq|pos
    · simp [← eq]
    rw [negMulLog]
    linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pos) pos.le]
  have u : t * negMulLog (1-y) ≤ y * negMulLog (1-t) := by
    rw [← m] at f ⊢
    linarith only [mul_le_mul_of_nonneg_left f hy.le]
  have v : t * negMulLog y + t * (y-t) ≤ y * negMulLog t := by
    rw [← m,negMulLog_mul a y]
    linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg y)]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  linarith only [u,v]

variable {n : Noise} {t y p r : ℝ}

open Priority

/-- Control the residual after subtracting one common tangent slope.
The logarithmic factor disappears even as both probabilities vanish. -/
private theorem residual {u : ℝ} (hp : 0 < p) (le : p ≤ u)
    (hi : u ≤ 1 / 4) (ratio : u ≤ 3 / 2 * p) :
    binEntropy p + (u-p)*binSlope u ≤ binEntropy u ∧
    binEntropy p - p*binSlope u ∈ Icc (0:ℝ) (2*p) := by
  have up := hp.trans_le le
  have pp : 0 < 1-p := by linarith
  have uq : 0 < 1-u := by linarith
  have a := Rati.Learning.sub_le_mul_log_div hp.le up.le (fun _ => up.ne')
  have b := Rati.Learning.sub_le_mul_log_div pp.le uq.le (fun _ => uq.ne')
  rw [log_div hp.ne' up.ne'] at a
  rw [log_div pp.ne' uq.ne'] at b
  have tangent : binEntropy p + (u-p)*binSlope u ≤ binEntropy u := by
    simp only [binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
    linarith only [a,b]
  refine ⟨tangent,?_,?_⟩
  · have e := log_nonpos pp.le (sub_le_self _ hp.le)
    have f := log_nonpos uq.le (sub_le_self _ up.le)
    simp only [binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
    linarith only [mul_le_mul_of_nonneg_left (log_le_log hp le) hp.le,
      mul_nonpos_of_nonneg_of_nonpos pp.le e,mul_nonpos_of_nonneg_of_nonpos hp.le f]
  · have z : -log (1-u) ≤ 2*p := by
      apply le_of_mul_le_mul_right _ uq
      linarith only [mul_log_lower uq,ratio,mul_le_mul_of_nonneg_left hi hp.le]
    have id : binEntropy u - u*binSlope u = -log (1-u) := by
      simp only [binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
      ring
    linarith only [z,id,tangent]

/-- Chord estimate in a flagged row. Probability p is the conditional
column-flag frequency, t the part charged to this reader, and r the
charged fraction measured with the original column marginal. -/
theorem collision_chord (h : VeryHigh n) (hy : Close n y) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc ((1 - corr n) * y) ((1 + corr n) * y))
    (lo : (1 - corr n) * (y * r) ≤ t)
    (lo' : (1 - corr n) * (y * (1 - r)) ≤ p - t)
    (hi : p - t ≤ (1 + corr n) * (y * (1 - r))) :
    binEntropy p - (1-r) * (y*unitCost n y) + 5*y*r*(1-r)/8 ≤ binEntropy t := by
  have k := corr_pos n
  have u := mul_le_mul_of_nonneg_right h.weak hy.pos.le
  have a : 31/32*y ≤ (1-corr n)*y := by linarith only [u,hy.pos]
  have b : (1+corr n)*y ≤ 33/32*y := by linarith only [u,hy.pos]
  have c : (1+corr n)*y ≤ 1/4 := by linarith only [b,hy.upper,h.small]
  have zp : 0 < p := by linarith only [hy.pos,a,hp.1]
  have pr := mul_nonneg hy.pos.le hr.1
  have nr := sub_nonneg.mpr hr.2
  have pn := mul_nonneg hy.pos.le nr
  have q := mul_nonneg pr nr
  have l : 31/32 * (y*r) ≤ t := by linarith only [lo,mul_le_mul_of_nonneg_right a hr.1]
  have j : 31/32 * (y*(1-r)) ≤ p-t := by linarith only [lo',mul_le_mul_of_nonneg_right a nr]
  have t0 : 0 ≤ t := by linarith only [pr,l]
  have tp : t ≤ p := by linarith only [pn,j]
  have g := entropy_remainder zp (by linarith only [hp.2,c]) t0 tp
  have loss : -(2*corr n)*(y*r*(1-r)) ≤ t-p*r := by
    linarith only [mul_le_mul_of_nonneg_right lo nr,mul_le_mul_of_nonneg_right hi hr.1]
  let d := binSlope ((1+corr n)*y)
  have dn : 0 ≤ d := sub_nonneg.mpr (log_le_log (zp.trans_le hp.2) (by linarith only [c]))
  have rem := residual zp hp.2 c (by linarith only [b,hp.1,a,hy.pos])
  have err : -(4*corr n)*(y*r*(1-r))*p ≤ (t-p*r)*(binEntropy p - p*d) := by
    unfold d
    linarith only [mul_le_mul_of_nonneg_right loss rem.2.1,
      mul_le_mul_of_nonneg_left rem.2.2 (mul_nonneg k.le q)]
  have net : -(4*corr n)*(y*r*(1-r))*p ≤
      (t-p*r)*binEntropy p + (1-r)*p*(binEntropy ((1+corr n)*y)-binEntropy p) := by
    unfold d at *
    linarith only [err,mul_le_mul_of_nonneg_left rem.1 (mul_nonneg nr zp.le),
      mul_le_mul_of_nonneg_right hi (mul_nonneg zp.le dn)]
  rw [unitCost,mul_div_cancel₀ _ hy.pos.ne',show (1-n.p)*(2*y) = (1+corr n)*y by
    unfold corr; ring]
  apply le_of_mul_le_mul_left _ zp
  linarith only [g,net,mul_le_mul l j (by linarith only [pn]) t0,
    mul_le_mul_of_nonneg_right (hp.2.trans b) q,
    mul_le_mul_of_nonneg_right h.weak (mul_nonneg q zp.le),mul_nonneg hy.pos.le q]

end Rati.Condensation.NoisyParity.Masks.Weak
