/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinarySecant

/-!
# Matching the payments of the two readers

The rate of one reader sets the other reader's rebate. When both
readers mark both bits the conditional mark probability is constant.
Otherwise it changes with the likelihood ratio of the bit pair.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Tangent
open Priority

variable {n : Noise} {x y z a b : ℝ}

variable {K r s g : ℝ} {f : Bool}

structure Window (n : Noise) (x : ℝ) : Prop where
  noise : n.p ∈ Icc (0.16 : ℝ) 0.3
  size : x ∈ Icc (0.011 : ℝ) 0.08

def rebate (f : Bool) (K x r g : ℝ) :=
  Contact.unit r (x * scale f g) - K - log g

def offer (n : Noise) (f : Bool) (K x r s : ℝ) : Side :=
  let a := rebate f K x s (2 * n.p)
  let b := rebate f K x s (2 * (1 - n.p))
  ⟨r,secant r (x * scale f (2 * (1 - n.p))),a,b,n.p*a+(1-n.p)*b⟩

theorem pay (p : 0 < x * scale f g) :
    x * scale f g * (K + log g + rebate f K x r g) = payment r (x * scale f g) := by
  unfold rebate Contact.unit
  linarith only [mul_div_cancel₀ (payment r (x * scale f g)) p.ne']

private theorem check {A : Side} (hr : 0 ≤ A.rate) (e : A.base = secant A.rate z)
    (hz : z < 1 / 2) (t : x * scale f g ∈ Ioc (0 : ℝ) z) :
    screen f (1 / 2) K x g (rebate f K x A.rate g) A := by
  have d : x * scale f g * (K + log g + rebate f K x A.rate g - A.base) =
      FlagBound.residual A.rate A.base (x * scale f g) := by
    rw [FlagBound.residual,← pay (K := K) t.1]
    ring
  rw [screen,d,e]
  exact ⟨residual_le hr hz (Ioc_subset_Icc_self t),_,⟨t.1.le,t.2.trans hz.le⟩,le_rfl,le_rfl⟩

namespace Window

variable (h : Window n x)
include h

theorem width : x ∈ Ioc (0 : ℝ) 0.08 := ⟨by linarith only [h.size.1],h.size.2⟩

theorem density : 2 * (1 - n.p) ∈ Icc (1.4 : ℝ) 1.68 := by
  constructor <;> linarith only [h.noise.1,h.noise.2]

theorem scaled (f : Bool) : x * scale f (2 * (1 - n.p)) ∈ Ioo (0 : ℝ) (1 / 2) := by
  have t := h.width
  cases f <;> simp only [scale,Bool.false_eq_true,↓reduceIte,mul_one]
  · exact ⟨mul_pos t.1 (by linarith only [h.density.1]),by
      linarith only [mul_le_mul t.2 h.density.2 (by linarith only [h.density.1]) (by norm_num)]⟩
  exact ⟨t.1,by linarith only [t.2]⟩

theorem screens (f : Bool) (K s : ℝ) (hr : 0 ≤ r) :
    Binary.Screens f n.p (1 / 2) K x (offer n f K x r s) (offer n f K x s r) := by
  have a := h.scaled f
  have b : x * scale f (2 * n.p) ∈ Ioc (0 : ℝ) (x * scale f (2 * (1 - n.p))) := by
    cases f
    · exact ⟨mul_pos h.width.1 (mul_pos two_pos n.pos),
        mul_le_mul_of_nonneg_left (show 2*n.p ≤ 2*(1-n.p) by linarith [n.small]) h.width.1.le⟩
    exact ⟨a.1,le_rfl⟩
  refine ⟨hr,?_,check (A := offer n f K x r s) hr rfl a.2 b,
    check (A := offer n f K x r s) hr rfl a.2 ⟨a.1,le_rfl⟩⟩
  exact (residual_zero _ _).symm.le.trans (residual_le hr a.2 ⟨le_rfl,a.1.le⟩)

theorem base (cap : K ≤ 1 - 2 * x)
    (test : Enough (2 * (1 - n.p)) (x * scale f (2 * (1 - n.p))) (r + s)) :
    K + log (2 * (1 - n.p)) ≤ (offer n f K x r s).base + (offer n f K x s r).base :=
  sum_secants h.width h.density rfl (h.scaled f) cap test

theorem cell (f : Bool) (hg : g ∈ Icc (2 * n.p) (2 * (1 - n.p))) :
    x * scale f g ∈ Ioc (0 : ℝ) 0.14 := by
  cases f
  · exact ⟨mul_pos h.width.1 ((mul_pos two_pos n.pos).trans_le hg.1),by
      change x*g ≤ 0.14
      linarith only [mul_le_mul h.width.2 (hg.2.trans h.density.2)
        ((mul_pos two_pos n.pos).le.trans hg.1) (by norm_num)]⟩
  simp only [scale,↓reduceIte,mul_one]
  exact ⟨h.width.1,by linarith only [h.width.2]⟩

theorem overlap (f : Bool) (hr : 0 ≤ r) (hs : 0 ≤ s) (cap : K ≤ 1)
    (hg : g ∈ Icc (2 * n.p) (2 * (1 - n.p))) :
    0 ≤ K + log g + rebate f K x s g + rebate f K x r g := by
  have t := h.cell f hg
  have k {d : ℝ} (nn : 0 ≤ d) : 0.9 ≤ Contact.unit d (x * scale f g) := by
    have lt : x * scale f g < 1 := by linarith only [t.2]
    rw [Contact.unit_eq]
    have b : 0 ≤ Contact.per (x * scale f g) :=
      div_nonneg (binEntropy_nonneg t.1.le lt.le) t.1.le
    linarith only [(Contact.meanLoss_bounds t.1 lt).1,t.2,
      mul_le_mul_of_nonneg_left t.2 t.1.le,mul_nonneg nn b]
  unfold rebate
  linarith only [k hr,k hs,cap,log_le_sub_one_of_pos ((mul_pos two_pos n.pos).trans_le hg.1),
    hg.2,h.density.2]

end Window

end Tangent

end Rati.Condensation.NoisyParity.Masks.Binary
