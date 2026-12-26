/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagExactLines
import Rati.Condensation.ParityFlagReduction

/-!
# A scalar test for recognition of a priority partition

For arbitrary report and label alphabets, a strict price certificate
either excludes the proposed costs or recovers the two local tests
that determine all equalities between labels.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)

variable {cap K D U τ δ Q L ε t : ℝ} {A B : Side} {f : Fund} [Finite S]

omit [Finite S] in
theorem ceiling (a : 0 ≤ A.rate) (b : 0 ≤ B.rate)
    (cheap : Axis.cost n F.T.x F.T.y F.T.s ≤ t) :
    F.weighted A B ≤ (1 + A.rate + B.rate) * t := by
  change max (max (F.T.law.given F.T.s Prod.fst) (F.T.law.given F.T.s Prod.snd))
    (information n + F.T.law.given F.T.s Prod.fst + F.T.law.given F.T.s Prod.snd -
      F.T.law.H F.T.s) ≤ t at cheap
  rw [max_le_iff,max_le_iff] at cheap
  unfold weighted
  linarith only [cheap.2,mul_le_mul_of_nonneg_left cheap.1.1 a,
    mul_le_mul_of_nonneg_left cheap.1.2 b]

theorem necessary (h : Refined n.p θ c cap F.x F.y K D U τ δ Q L ε A B f)
    (hm : F.E.mass ≤ cap) (order : F.Order δ) (cheap : Axis.cost n F.T.x F.T.y F.T.s ≤ t) :
    information n + D + F.x * A.lower + F.y * B.lower - F.x * F.y * U ≤
      (1 + A.rate + B.rate) * t := by
  linarith only [F.refined h hm order,F.ceiling h.left.rate h.right.rate cheap,
    F.penalty_nn h.slack f,F.gap_nn h.threshold h.limit h.var h.left h.rows,
    F.swap.gap_nn h.threshold h.limit h.var h.right h.cols]

/-- Sufficient conditions at the stationary prices, where the lower
bound need only be weak. -/
theorem recognize (h : Refined n.p θ c cap F.x F.y K D U τ δ Q L ε A B f)
    (hm : F.E.mass ≤ cap) (order : F.Order δ) (cheap : Axis.cost n F.T.x F.T.y F.T.s ≤ t)
    (he : 0 < ε) (a : 0 < A.rate) (b : 0 < B.rate)
    (mass : f.M = 1 - F.x - F.y + 2 * (1 - n.p) * F.x * F.y)
    (left : A.lower = n.p * A.off + (1 - n.p) * A.on)
    (right : B.lower = n.p * B.off + (1 - n.p) * B.on)
    (fee : F.x * τ = B.rate * binEntropy (2 * (1 - n.p) * F.x))
    (cap_lt : c < 1 - 2 * (1 - n.p) * F.x)
    (price : (1 + A.rate + B.rate) * t ≤
      information n + D + F.x * A.lower + F.y * B.lower - F.x * F.y * U) :
    LocalTable F.T.s := by
  have p := F.penalty_nn h.slack f
  have u := F.gap_nn h.threshold h.limit h.var h.left h.rows
  have v := F.swap.gap_nn h.threshold h.limit h.var h.right h.cols
  have z : F.penalty ε f + F.gap K (τ - δ + ε) δ A B + F.swap.gap K τ δ B A ≤ 0 := by
    linarith only [F.refined h hm order,F.ceiling h.left.rate h.right.rate cheap,price]
  obtain ⟨bill,miss,none,exact_mass⟩ := F.exact_of_tight (f := f) he (by linarith only [z,u,v])
  have s := F.tight h.threshold h.limit h.var h.left h.rows a left (by linarith only [z,p,v])
  have r := F.swap.tight h.threshold h.limit h.var h.right h.cols b right (by linarith only [z,p,u])
  have e : F.Exact := F.active_exact bill miss none (by linarith only [mass,exact_mass])
  have all (j : J) (i : I) (a : θ ≤ F.swap.E.freq j) (b : θ ≤ F.swap.E.swap.freq i) :
      F.swap.asks j i = 1 := (F.together bill miss b a).2.1
  exact ⟨F.flag,F.swap.flag,assemble F.flag F.swap.flag (F.first s e bill miss)
    (F.swap.second r (F.active_swap e) fee cap_lt h.limit.1 all)⟩

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
