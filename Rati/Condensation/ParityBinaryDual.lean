/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryQuiet

/-!
# Entropy prices with a separate allowance for the intersection
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

variable {θ K a b D t : ℝ} {A B : Side} {flat : Bool}

def Marked (θ : ℝ) (A : Side) (a : ℝ) : Prop :=
  ∀ i, θ ≤ T.freq i → A.lower ≤ negMulLog (T.line i T.z) + A.rate * entropy (T.line i) +
    a + (T.grid.cond i).expect (fun j => T.d (i,j) * T.credit A (i,j))

theorem basic (ht : θ ∈ Icc n.p (1 - n.p)) (h : 0 ≤ A.rate)
    (c : Corners n.p θ A.rate 1 A.off A.on A.lower) : T.Marked θ A 0 := by
  intro i large
  obtain ⟨u,hu,v,hv,e,d⟩ := T.split_credit i A
  have b := c.bound h zero_le_one n.pos.le ht hu hv (large.trans_eq e.symm)
  rw [e,one_mul,payment,show 1-T.freq i = T.line i T.z by unfold freq; ring] at b
  have k : binEntropy (T.freq i) ≤ entropy (T.line i) := freq_le _ _
  rw [d]
  linarith only [b,mul_le_mul_of_nonneg_left k h]

theorem line_bound (i : I) (ht : θ ∈ Icc (0 : ℝ) 1) (f : T.Flat θ flat)
    (h : Binary.Screens flat n.p θ K (T.swap.width θ) A B) (g : T.Marked θ A a) :
    T.mark θ i * (A.lower - a) + (T.grid.cond i).expect (fun j => T.paid θ K A B (i, j)) ≤
      negMulLog (T.line i T.z) + A.rate * entropy (T.line i) := by
  rcases le_or_gt θ (T.freq i) with big|small
  · have k := g i big
    simp only [mark,paid,big,↓reduceIte,one_mul,ProbDist.expect,mul_neg,
      Finset.sum_neg_distrib] at k ⊢
    linarith only [k]
  have k := T.quiet i small ht f h
  rw [payment,show 1-T.freq i = T.line i T.z by unfold freq; ring] at k
  have e : binEntropy (T.freq i) ≤ entropy (T.line i) := freq_le _ _
  rw [mark,ite_eq_right (not_le.mpr small),zero_mul,zero_add]
  exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left e h.rate))

theorem axis_bound (ht : θ ∈ Icc (0 : ℝ) 1) (f : T.Flat θ flat)
    (h : Binary.Screens flat n.p θ K (T.swap.width θ) A B) (g : T.Marked θ A a) :
    T.width θ * (A.lower - a) + T.P.expect (T.paid θ K A B) ≤ T.charge T.z + A.rate * T.cost := by
  have k := T.x.marginal.p.expect_mono (fun i => T.line_bound i ht f h g)
  rw [ProbDist.expect_add,ProbDist.expect_mul_const,ProbDist.expect_add,
    ProbDist.expect_const_mul] at k
  rw [T.grid.mean_row]
  exact k

/-- The correction for cells where both lines are marked. -/
def overlap (θ K : ℝ) (A B : Side) (w : I × J) :=
  T.mark θ w.1 * T.swap.mark θ w.2 * T.d w *
    (K + log (T.grid.ratio w) + T.credit A w + T.credit B w)

theorem cell_bound (h : K + log (2 * (1 - n.p)) ≤ A.base + B.base) (θ : ℝ) (w : I × J) :
    K * T.d w + T.d w * log (T.grid.ratio w) - T.overlap θ K A B w ≤
      T.paid θ K A B w + T.swap.paid θ K B A w.swap := by
  have l : K + log (T.grid.ratio w) ≤ A.base + B.base := by
    apply le_trans _ h
    exact add_le_add le_rfl (log_le_log (T.grid.ratio_pos _) ((T.grid.ratio_mem w).2.trans
      (by unfold corr; linarith)))
  have a := mul_le_mul_of_nonneg_left l (T.d_mem w).1
  have e (r : Side) : T.swap.credit r w.swap = T.credit r w := by
    simp [credit,swap,eq_comm]
  simp only [paid,overlap,mark,e,show T.swap.grid = T.grid.swap from rfl,
    RareEvent.ratio_swap,Prod.fst_swap,Prod.snd_swap,
    show T.swap.d w.swap = T.d w from rfl,show T.swap.swap = T from rfl]
  split_ifs <;> linarith only [a]

theorem both (h : K + log (2 * (1 - n.p)) ≤ A.base + B.base) (θ : ℝ) :
    K * T.mass + T.P.expect (fun w => T.d w * log (T.grid.ratio w)) -
      T.P.expect (T.overlap θ K A B) ≤
      T.P.expect (T.paid θ K A B) + T.swap.P.expect (T.swap.paid θ K B A) := by
  have k := T.P.expect_mono (T.cell_bound h θ)
  rw [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,mean_d,
    ProbDist.expect_add] at k
  rw [show T.swap.P = T.grid.swap.P from rfl,RareEvent.mean_swap]
  exact k

/-- An extra allowance a or b per marked line may be covered by
the joint remainder. This makes the bound valid for random records. -/
theorem dual {s : Bool} (ht : θ ∈ Icc (0 : ℝ) 1)
    (f : T.Flat θ flat) (e : T.swap.Flat θ s)
    (u : Binary.Screens flat n.p θ K (T.swap.width θ) A B) (g : T.Marked θ A a)
    (v : Binary.Screens s n.p θ K (T.width θ) B A) (k : T.swap.Marked θ B b)
    (h : K + log (2 * (1 - n.p)) ≤ A.base + B.base)
    (l : D ≤ K * T.mass - negMulLog (1 - T.mass)) :
    information n + D + T.width θ * (A.lower - a) + T.swap.width θ * (B.lower - b) -
        T.P.expect (T.overlap θ K A B) + T.room ≤
      T.joint + A.rate * T.cost + B.rate * T.swap.cost := by
  have r := T.swap.axis_bound ht e v k
  rw [room]
  rw [show T.swap.z = T.z from rfl] at r
  linarith only [l,T.both h θ,T.axis_bound ht f u g,r]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
