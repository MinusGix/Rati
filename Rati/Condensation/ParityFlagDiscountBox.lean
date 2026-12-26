/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagDiscountMix

/-!
# The most expensive corner of the reserve

The reserve decreases with either flag mass and increases with noise.
It suffices to check it at the largest widths and smallest noise. That
one comparison covers both the uniform rebate and the surcharge on
announcements outside the marked rectangle.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {p q θ c K D τ L x y u v : ℝ} {f : Fund}

theorem Fund.Valid.shrink (h : f.Valid p c 0.31 x y K D τ L) (le : p ≤ q)
    (hx : u ∈ Icc (0 : ℝ) x) (hy : v ∈ Icc (0 : ℝ) y) :
    f.Valid q c 0.31 u v K D τ L := by
  have a := mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)
  refine ⟨h.cap_lt,h.mass,h.slope,h.price,h.silent,h.linear,h.tangent,h.density,h.extra,
    (mul_le_mul_of_nonneg_right a h.extra).trans h.stray,?_⟩
  linarith only [h.fee,le,mul_le_mul_of_nonneg_left (add_le_add hx.2 hy.2) h.extra,
    mul_le_mul_of_nonneg_right a (sq_nonneg (f.d-f.ν))]

theorem solvedBox_of_faces {t z a b : ℝ} {A B : Tariff} {X X' Y Y' : Bid}
    (hp : 0 ≤ p) (hq : q ≤ 1 - c) (ht : θ ≤ c) (hc : c ∈ Icc (1 / 2 : ℝ) 1)
    (band : Band p q t z a b) (hA : A.Valid θ) (hB : B.Valid θ) (pos : 0 ≤ τ)
    (base : K + log (2 * (1 - p)) + L ≤ A.base + B.base)
    (fund : f.Valid p c 0.31 X'.mass Y'.mass K D τ L)
    (l : Face p θ c K τ A B X X' Y Y' (a + D - (A.rate + B.rate) * t))
    (h : Face q θ c K τ A B X X' Y Y' (b + D - (A.rate + B.rate) * z)) :
    SolvedBox p q θ X.mass X'.mass Y.mass Y'.mass := by
  intro n hn x hx y hy
  obtain ⟨s,r,m,e⟩ := mix_exists hn
  have pq := hn.1.trans hn.2
  have ht' := ht.trans hc.2
  have face := Face.noise m ⟨hp,pq.trans hq⟩ ⟨hp.trans pq,hq⟩
    (by linarith only [hc.1]) hA.1 hB.1 ht' l h
  rw [← e] at face
  obtain ⟨U,V,i,j,d⟩ := face.fill (by linarith only [n.small]) hA.1 hB.1 ht' hx hy
  obtain ⟨tgt,save⟩ := band n s r m e
  rw [← i,← j]
  apply d.solved hA hB hc (hn.2.trans hq) ht pos _ (fund.shrink hn.1
    ⟨d.left.le,i.trans_le hx.2⟩ ⟨d.right.le,j.trans_le hy.2⟩)
  · linarith only [save,mul_le_mul_of_nonneg_left tgt (add_nonneg hA.1 hB.1),m.same D]
  exact (add_le_add (add_le_add le_rfl (log_le_log (by linarith only [n.small])
    (by linarith only [hn.1]))) le_rfl).trans base

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
