/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagRecognition
import Rati.Condensation.ParityFlagIdentity

/-!
# Exact stationary support of a priority rule

At stationary singleton prices the dual value is at least the pin
score with its three weights. Consequently all cheap tables for
which the scalar tests hold must be priority tables.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

namespace Marked

open Cells

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] {θ c : ℝ}
    (F : Marked n I J S θ c)

open Priority
variable {cap K U τ δ Q L ε : ℝ} {A B : Side} {f : Fund}

/-- This form uses only scalar comparisons with a strict reserve.
No strict lower bound on the objective is needed near equality. -/
theorem support [Finite S]
    (h : Refined n.p θ c cap F.x F.y K (K - silence n.p F.x F.y) U τ δ Q L ε A B f)
    (hm : F.E.mass ≤ cap) (order : F.Order δ)
    (cheap : Axis.cost n F.T.x F.T.y F.T.s ≤ pinScore n)
    (hx : F.x ≤ 1 / 4) (hy : F.y ≤ 1 / 4) (he : 0 < ε) (a : 0 < A.rate) (b : 0 < B.rate)
    (mass : f.M = silence n.p F.x F.y) (tangent : K = 1 + log f.M)
    (ax : Touch n.p K F.x B.rate A) (ay : Touch n.p K F.y A.rate B)
    (fee : F.x * τ = B.rate * binEntropy (2 * (1 - n.p) * F.x))
    (price : 2 * (1 - n.p) * (K + log (2 * (1 - n.p)) + A.on + B.on) = U + τ)
    (cap_lt : c < 1 - 2 * (1 - n.p) * F.x)
    (fixed : Stationary n F.x F.y A.rate B.rate) :
    LocalTable F.T.s := by
  refine F.recognize h hm order cheap he a b mass ax.price ay.price fee cap_lt ?_
  rw [telescope ax ay fee price (tangent.trans (by rw [mass]))]
  exact anchor fixed ⟨F.left,hx⟩ ⟨F.right,hy⟩ a.le b.le

end Marked

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
