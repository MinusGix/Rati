/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryExact

/-!
# One priced singleton suffices at the common binary tie
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Anchor

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    {T : Channel n I J S} {x δ : ℝ} {i : I} {j : J}

private theorem marked {A : Side} (l : T.Single x i) (small : T.line i T.z ≤ 0.06)
    (full : A.lower = n.p * A.off + (1 - n.p) * A.on) (prices : A.off ≤ 2.6 ∧ A.on ≤ 2.6) :
    T.Marked (1 / 2) A (-(A.rate * entropy (T.line i))) := by
  intro a big
  rw [(l.only a).mp big]
  obtain ⟨u,hu,v,hv,e,d⟩ := T.split_credit i A
  have f := holes ((T.line i).nonneg T.z) small
  rw [freq] at e
  rw [full,d]
  linarith only [f,e,mul_le_mul_of_nonneg_left prices.1 (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left prices.2 (sub_nonneg.mpr hv.2)]

/-- For one orientation of the intersection the weighted costs of the
two ordered tests are bounded by the actual joint and singleton costs. -/
theorem Pair.compare (p : T.Pair x i j) (w : T.Under n.target)
    (c : Anchor.Center n x) (hd : δ ∈ Icc (0.2 : ℝ) 0.25)
    (paid : T.swap.Fund x δ (2 * (1 - n.p) * x) j) :
    Priority.weighted n 0 δ (2*x) (2*x) ≤ T.joint + δ * T.swap.cost := by
  let A := Anchor.quote n x 0 0.614 δ
  let B := Anchor.quote n x δ 0.786 0
  let g := 2*(1-n.p)
  let K := Anchor.K n x
  let U := g * (K + log g + A.on + B.on)
  let τ := δ * binEntropy (g*x) / x
  let off := 2*n.p * (K + log (2*n.p) + A.off + B.off)
  have nn : 0 ≤ δ := by linarith only [hd.1]
  have hA : Anchor.Tariff A.rate A.base := Or.inl ⟨rfl,rfl⟩
  have hB : Anchor.Tariff B.rate B.base := Or.inr ⟨hd,rfl⟩
  have left : Binary.Screens false n.p (1/2) K (T.swap.width (1/2)) A B := by
    rw [p.right.width]
    exact ⟨hA.range.1,hA.base,
      quiet_touch (A := A) (K := K) hA (c.unit c.off),
      quiet_touch (A := A) (K := K) hA (c.unit c.on)⟩
  have right : Binary.Screens false n.p (1/2) K (T.width (1/2)) B A := by
    rw [p.left.width]
    exact ⟨hB.range.1,hB.base,
      quiet_touch (A := B) (K := K) hB (c.unit c.off),
      quiet_touch (A := B) (K := K) hB (c.unit c.on)⟩
  have first := c.touch 0 0.614 δ
  have last := c.touch δ 0.786 0
  have s : K - silence n.p x x ≤ K * T.mass - negMulLog (1 - T.mass) := by
    have a : 0 < silence n.p x x := by linarith only [c.silent.1]
    simpa using (silent_bound (μ := 0) (k := K) w.rare (by norm_num) a le_rfl le_rfl)
  have d := T.dual (flat := false) (s := false) (θ := 1/2) (by norm_num)
    (by simp [Flat]) (by simp [Flat]) left
    (marked p.left p.row first.price (c.prices ⟨nn,hd.2⟩ _ _)) right
    (marked p.right p.col last.price (c.prices (by norm_num) _ _)) c.base s
  have overlap := p.left.same p.right (p.aligned w c.span)
    (K := K) (A := A) (B := B) (le_max_left 0 off) (c.nonneg nn)
    (le_max_right 0 off) le_rfl
  change _ ≤ T.width _ * T.swap.width _ * U at overlap
  have fee : x * τ = δ * binEntropy (g*x) := mul_div_cancel₀ _ c.pos.ne'
  have e := telescope (n := n) (A := A) (B := B) (K := K) (x := x) (y := x)
    (τ := τ) (U := U - τ) first last fee
    (by change U = U - τ + τ; ring) rfl
  rw [p.left.width,p.right.width] at d overlap
  rw [Fund,T.swap_room] at paid
  rw [show A.rate = 0 from rfl,show B.rate = δ from rfl] at d e
  change information n + (K - silence n.p x x) + x * A.lower + x * B.lower - x*x*(U-τ) =
    Priority.weighted n 0 δ (2*x) (2*x) at e
  change x * δ * binEntropy (g*x) ≤ x * δ * entropy (T.swap.line j) + T.room at paid
  linarith only [d,overlap,paid,e,congrArg (x * ·) fee]

/-- The collision lemma chooses the reader whose cost will be priced. -/
theorem Pair.comparison (p : T.Pair x i j) (w : T.Under n.target)
    (c : Anchor.Center n x) (hd : δ ∈ Icc (0.2 : ℝ) 0.25)
    (loss : δ * binEntropy (2 * (1 - n.p) * x) ≤ 0.8 * (2 * (1 - n.p) * x)) :
    Priority.weighted n 0 δ (2*x) (2*x) ≤ T.joint + δ * max T.cost T.swap.cost := by
  have e := p.left.corner p.right (p.aligned w c.span)
  have a : 2 * (1 - n.p) * x ∈ Icc (0:ℝ) 0.1176 :=
    ⟨(c.unit c.on).1.le,(mul_le_mul c.on.2 c.size.2 c.pos.le (by norm_num)).trans
      (by norm_num)⟩
  have k := p.budget e a (mul_comm _ _).le (by linarith only [hd.1] : 0 ≤ δ)
    loss (by norm_num) (by norm_num) (by linarith only [c.on.2])
  have nn : 0 ≤ δ := by linarith only [hd.1]
  rcases k with l|r
  · have u := p.flip.compare w.flip c hd l
    rw [T.swap_joint] at u
    exact u.trans (by gcongr; exact le_max_left _ _)
  exact (p.compare w c hd r).trans (by gcongr; exact le_max_right _ _)

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
