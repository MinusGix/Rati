/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryWeighted
import Rati.Condensation.ParityBinaryMarked
import Rati.Condensation.ParityBinaryCollision

/-!
# One marked line on each side

All the weight can be put on one singleton. Keep the slack for
missing announcements, randomness at nonsilent labels and any
change to the probability of silence. This also controls equality.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

open Tangent

variable {r s g v : ℝ}

/-- The entropy from the missing part of a marked line more than
pays for the missing credits, even after keeping a linear margin. -/
private theorem full_mark (h : Terms n x) (l : T.Single x i) (small : T.line i T.z ≤ 0.06)
    (low : 1 + log (1 - 2 * x) ≤ K) (hs : s ∈ Icc 0 (whole n x)) (r : ℝ) :
    T.Marked (1 / 2) (offer n false K x r s)
      (-(r * entropy (T.line i) + T.line i T.z / 20)) := by
  intro k big
  rw [(l.only k).mp big]
  let A := offer n false K x r s
  have a : A.off ≤ 2.75 := h.fee low ⟨le_rfl,by linarith [n.small]⟩ hs
  have b : A.on ≤ 2.75 := h.fee low ⟨by linarith [n.small],le_rfl⟩ hs
  obtain ⟨u,hu,w,hw,e,d⟩ := T.split_credit i A
  have y := Tangent.holes ((T.line i).nonneg T.z) small
  rw [freq] at e
  change n.p * A.off + (1-n.p) * A.on ≤ negMulLog (T.line i T.z) +
    r * entropy (T.line i) + _ + (T.grid.cond i).expect (fun j => T.d (i,j) * T.credit A (i,j))
  rw [d]
  linarith only [y,e,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu.2),
    mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hw.2)]

theorem Square.quiet_single (e : T.Square x) (l : T.Single x i) (r : T.swap.Single x j)
    (d : T.Corner x g i j) :
    side n.p (2 * x) ≤ T.quietCost + x * binEntropy (x * g) := by
  have k : T.chance i = x*g := by
    have a := (Single.pure (T := T) r).2 i j (ite_eq_left r.active)
    rwa [d.density,show scale false g = g from rfl] at a
  have c : T.x.marginal.p.expect (fun u => T.tag u * binEntropy (T.chance u)) =
      x * binEntropy (x*g) := by
    rw [Channel.tag,l.sum,k]
  simp only [quietCost,sub_mul,one_mul,ProbDist.expect_sub,c,sub_add_cancel]
  exact e.singleton

/-- Charge the right reader. The opposite orientation follows by transposition. -/
private theorem charge_right (e : T.Square x) (h : Terms n x) (w : T.Under v)
    (l : T.Single x i) (r : T.swap.Single x j) (d : T.Corner x g i j)
    (a : T.line i T.z ≤ 0.06) (b : T.swap.line j T.z ≤ 0.06)
    (paid : x * (1.01 * whole n x) * binEntropy (x * g) ≤
      x * (1.01 * whole n x) * entropy (T.swap.line j) + T.room) :
    Priority.joint n.p (2 * x) (2 * x) + whole n x * side n.p (2 * x) +
      T.room / 101 + T.deviation + x * (T.line i T.z + T.swap.line j T.z) / 20 ≤
      T.joint + whole n x * v := by
  have k := (e.slope_bounds h.toWindow).1
  have u : Enough (2 * (1 - n.p)) (x * scale false (2 * (1 - n.p))) (0 + whole n x) := by
    rw [zero_add]
    exact h.single
  have z := e.weighted h.toWindow w (Single.pure r) (Single.pure l)
    le_rfl h.whole_pos.le u (full_mark h l a k ⟨h.whole_pos.le,le_rfl⟩ _)
      (full_mark h r b k ⟨le_rfl,h.whole_pos.le⟩ _)
  rw [show T.swap.z = T.z from rfl] at z
  have f := e.flip.quiet_single r l d.flip
  linarith only [z,paid,mul_le_mul_of_nonneg_left f h.whole_pos.le]

theorem Square.single_cost (e : T.Square x) (h : Terms n x) (w : T.Under v)
    (l : T.Single x i) (r : T.swap.Single x j) (a : T.line i T.z ≤ 0.06)
    (b : T.swap.line j T.z ≤ 0.06) (m : T.mass ≤ 0.155) :
    Priority.joint n.p (2 * x) (2 * x) + whole n x * side n.p (2 * x) +
      T.room / 101 + T.deviation + x * (T.line i T.z + T.swap.line j T.z) / 20 ≤
      T.joint + whole n x * v := by
  let g := T.grid.ratio (i,j)
  have d : T.Corner x g i j := ⟨l.weight,r.weight,rfl⟩
  have hg := T.ratio_range (i,j)
  have t : x*g ∈ Ioc (0:ℝ) 0.14 := h.cell false hg
  obtain ⟨u,y⟩ := h.bill hg
  have paid := d.afford (Ioc_subset_Icc_self t) le_rfl (hg.2.trans h.density.2)
    m (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.01) h.whole_pos.le) u y l.quiet r.quiet
  rcases paid with p|p
  · rw [← T.swap_room] at p
    have q := charge_right e.flip h w.flip r l d.flip b a p
    rw [T.swap_room,T.swap_joint,T.swap_deviation,show T.swap.z = T.z from rfl,
      show T.swap.swap = T from rfl] at q
    linarith only [q]
  exact charge_right e h w l r d a b p

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
