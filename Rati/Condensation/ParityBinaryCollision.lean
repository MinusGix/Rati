/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryCorner

/-!
# A collision bound uniform in the common width

If the same label dominates both marked lines, partition at half
the conditional mass of their intersection. Either the joint charge
suffices on its own, or one line pays at least half the entropy.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

variable {c r δ : ℝ}

private theorem half_cost {a : ProbDist S ℝ} {s : S}
    (hc : c ∈ Icc (0 : ℝ) 0.14) (big : 1 - c < a s) (le : a s ≤ 1 - c / 2) :
    binEntropy c ≤ 2 * entropy a := by
  have h := strictConcave_binEntropy.concaveOn.2
    (show c ∈ Icc (0 : ℝ) 1 from ⟨hc.1,by linarith [hc.2]⟩)
    (left_mem_Icc.mpr zero_le_one) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,mul_zero,binEntropy_zero,add_zero,one_div,inv_mul_eq_div] at h
  have k : binEntropy (c / 2) ≤ entropy a := by
    apply capped a (by constructor <;> linarith [hc.1,hc.2])
    intro u
    rcases eq_or_ne u s with rfl|ne
    · exact le
    linarith only [big,pair_le a ne,hc.2]
  linarith only [h,k]

theorem Corner.afford (e : T.Corner x r i j) (hc : c ∈ Icc (0 : ℝ) 0.14)
    (cap : c ≤ x * r) (upper : r ≤ 1.68) (mass : T.mass ≤ 0.155)
    (a : 0 ≤ δ) (budget : δ * binEntropy c ≤ 1.386 * (x * r))
    (price : δ * binEntropy c ≤ 1.5 * x)
    (left : T.line i T.z ≤ 1 / 2) (right : T.swap.line j T.z ≤ 1 / 2) :
    x * δ * binEntropy c ≤ x * δ * entropy (T.line i) + T.room ∨
    x * δ * binEntropy c ≤ x * δ * entropy (T.swap.line j) + T.room := by
  refine e.bill_of_shared ⟨hc.1,by linarith only [hc.2]⟩ cap a budget ?_ left right
  intro s ps hs ht
  have d := mul_nonneg e.pos.le a
  have b := mul_le_mul_of_nonneg_left price e.pos.le
  have u := mul_le_mul_of_nonneg_left upper (sq_nonneg x)
  have h := e.shared (u := 0.86) (k := 4.7) ps (by linarith only [hs,hc.2])
    (by linarith only [ht,hc.2]) (by norm_num) (by norm_num) (by linarith only [mass])
  rcases le_or_gt (T.line i s) (1-c / 2) with l|l
  · left
    linarith only [mul_le_mul_of_nonneg_left (half_cost hc hs l) d,h,b,u,sq_nonneg x]
  rcases le_or_gt (T.swap.line j s) (1-c / 2) with q|q
  · right
    linarith only [mul_le_mul_of_nonneg_left (half_cost hc ht q) d,h,b,u,sq_nonneg x]
  have g := e.shared (u := 0.93) (k := 5.5) ps (by linarith only [l,hc.2])
    (by linarith only [q,hc.2]) (by norm_num) (by norm_num) (by linarith only [mass])
  have nn : 0 ≤ entropy (T.line i) :=
    (binEntropy_nonneg (unit _ T.z).1 (unit _ T.z).2).trans (binary_le (T.line i) T.z)
  left
  linarith only [g,b,u,sq_nonneg x,mul_nonneg d nn]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
