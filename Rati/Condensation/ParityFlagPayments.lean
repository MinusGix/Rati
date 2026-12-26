/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagCorners
import Rati.Condensation.ParitySilenceRows

/-!
# Payments on a marked row and an unmarked row

Mark when the conditional frequency of the exceptional event reaches
a chosen threshold. A marked row pays a fixed amount less a credit
for each actual announcement. An unmarked row pays a base rate, or
covers a marked column's credit and the cell's log likelihood.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

/-- A singleton multiplier, a base rate, prices for the two bit
relations and a lower bound for a marked report. -/
structure Side where
  rate : ℝ
  base : ℝ
  off : ℝ
  on : ℝ
  lower : ℝ

/-- An unmarked row only needs the mass y of marked columns. -/
structure QuietSide (p θ K y : ℝ) (A B : Side) : Prop where
  rate : 0 ≤ A.rate
  base : 0 ≤ residual A.rate A.base θ
  off : Quiet A.rate A.base θ (y * (2 * p))
    (y * (2 * p) * (K + log (2 * p) + B.off - A.base))
  on : Quiet A.rate A.base θ (y * (2 * (1 - p)))
    (y * (2 * (1 - p)) * (K + log (2 * (1 - p)) + B.on - A.base))

/-- Include the four marked-row tests used by the binary bound. -/
structure Ready (p θ K y : ℝ) (A B : Side) : Prop extends QuietSide p θ K y A B where
  marked : Corners p θ A.rate 1 A.off A.on A.lower

variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)
    {θ K : ℝ} {A B : Side}

def mark (θ : ℝ) (i : I) : ℝ := if θ ≤ E.freq i then 1 else 0

def width (θ : ℝ) := E.x.marginal.p.expect (mark E θ)

theorem mark_mem (θ : ℝ) (i : I) : mark E θ i ∈ Icc (0 : ℝ) 1 := by
  unfold mark
  split <;> simp

theorem width_nonneg (θ : ℝ) : 0 ≤ width E θ := mean_nonneg _ fun i => (mark_mem E θ i).1

def credit (A : Side) (w : I × J) :=
  if E.x.bit w.1 = E.y.bit w.2 then A.on else A.off

def paid (θ K : ℝ) (A B : Side) (w : I × J) :=
  if θ ≤ E.freq w.1 then -(E.d w * credit E A w)
  else E.d w * (A.base + mark E.swap θ w.2 *
    (K + log (E.ratio w) + credit E B w - A.base))

private theorem agreements (i : I) :
    (E.cond i).expect (fun j => if E.x.bit i = E.y.bit j then 1 else 0) = 1 - n.p := by
  simp only [ProbDist.expect,RareEvent.cond_eq,mul_assoc]
  let f (b : Bool) := 4 * cell n (E.x.bit i) b * (if E.x.bit i = b then 1 else 0)
  change E.y.marginal.p.expect (fun j => f (E.y.bit j)) = _
  rw [fair_mean]
  unfold f
  cases E.x.bit i <;> norm_num [cell] <;> ring

theorem split_credit (i : I) (A : Side) :
    ∃ u ∈ Icc (0 : ℝ) n.p, ∃ v ∈ Icc (0 : ℝ) (1 - n.p), u + v = E.freq i ∧
      (E.cond i).expect (fun j => E.d (i,j) * credit E A (i,j)) = u * A.off + v * A.on := by
  let g (j : J) : ℝ := if E.x.bit i = E.y.bit j then 1 else 0
  let v (j : J) := g j * E.d (i,j)
  let u (j : J) := (1 - g j) * E.d (i,j)
  have hg (j) : g j ∈ Icc (0 : ℝ) 1 := by unfold g; split <;> simp
  have up : (E.cond i).expect u ∈ Icc (0 : ℝ) n.p := by
    refine ⟨mean_nonneg _ (fun j => mul_nonneg (sub_nonneg.mpr (hg j).2)
      (E.d_mem (i,j)).1),?_⟩
    apply le_trans ((E.cond i).expect_mono (g := fun j => 1 - g j) fun j =>
      mul_le_of_le_one_right (sub_nonneg.mpr (hg j).2) (E.d_mem (i,j)).2)
    rw [ProbDist.expect_sub,ProbDist.expect_const,show (E.cond i).expect g = _ from agreements E i]
    linarith
  have vp : (E.cond i).expect v ∈ Icc (0 : ℝ) (1 - n.p) :=
    ⟨mean_nonneg _ (fun j => mul_nonneg (hg j).1 (E.d_mem (i,j)).1),
      ((E.cond i).expect_mono (g := g) fun j => mul_le_of_le_one_right
        (hg j).1 (E.d_mem (i,j)).2).trans_eq (agreements E i)⟩
  have sum : (E.cond i).expect u + (E.cond i).expect v = E.freq i := by
    rw [← ProbDist.expect_add]
    apply congrArg (E.cond i).expect
    funext j
    dsimp [u,v]
    ring
  have eq (j : J) : E.d (i,j) * credit E A (i,j) = u j * A.off + v j * A.on := by
    unfold credit u v g
    dsimp only
    split <;> ring
  simp only [eq,ProbDist.expect_add,ProbDist.expect_mul_const]
  exact ⟨_,up,_,vp,sum,rfl⟩

theorem marked_credit (i : I) (large : θ ≤ E.freq i)
    (ht : θ ∈ Icc n.p (1 - n.p)) (hr : 0 ≤ A.rate)
    (h : Corners n.p θ A.rate 1 A.off A.on A.lower) :
    A.lower ≤ payment A.rate (E.freq i) +
      (E.cond i).expect (fun j => E.d (i,j) * credit E A (i,j)) := by
  obtain ⟨u,up,v,vp,sum,price⟩ := split_credit E i A
  rw [price]
  have b := h.bound hr zero_le_one n.pos.le ht up vp (large.trans_eq sum.symm)
  rw [sum,one_mul] at b
  linarith only [b]

theorem QuietSide.credit_bound (i : I) (small : E.freq i < θ)
    (ht : θ ∈ Icc (0 : ℝ) 1) (h : QuietSide n.p θ K (width E.swap θ) A B) :
    (E.cond i).expect (fun j => paid E θ K A B (i,j)) ≤ payment A.rate (E.freq i) := by
  let g (j : J) := E.ratio (i,j) * E.d (i,j)
  let v (j : J) := g j * (K + log (E.ratio (i,j)) + credit E B (i,j) - A.base)
  have eq : E.y.marginal.p.expect g = E.freq i := by
    simp only [RareEvent.freq,g,ProbDist.expect,RareEvent.cond_eq,mul_assoc]
  have pos (j : J) : 0 ≤ g j := mul_nonneg (E.ratio_pos _).le (E.d_mem _).1
  have pay (j : J) : Quiet A.rate A.base θ (width E.swap θ * g j) (width E.swap θ * v j) := by
    unfold v g
    rcases E.binary (i,j) with zero|one
    · simp only [zero,mul_zero,zero_mul]
      exact Quiet.zero ht.1 h.base
    rw [one,mul_one,← mul_assoc]
    by_cases a : E.x.bit i = E.y.bit j
    · have r : E.ratio (i,j) = 2 * (1 - n.p) := by simp [RareEvent.ratio,cell,a]; ring
      simp only [r,credit,a,↓reduceIte]
      exact h.on
    have r : E.ratio (i,j) = 2 * n.p := by simp [RareEvent.ratio,cell,a]; ring
    simp only [r,credit,a,↓reduceIte]
    exact h.off
  have b := quiet_sum E.y.marginal (mark E.swap θ) g v (mark_mem _ _) pos h.rate
    ht h.base (eq.trans_le small.le) pay
  have split : (E.cond i).expect (fun j => paid E θ K A B (i,j)) =
      A.base * E.freq i + E.y.marginal.p.expect (fun j => mark E.swap θ j * v j) := by
    rw [← eq,← ProbDist.expect_const_mul,← ProbDist.expect_add]
    apply Finset.sum_congr rfl
    intro j _
    simp only [paid,not_le.mpr small,↓reduceIte,v,g,RareEvent.cond_eq]
    ring
  rw [eq,residual] at b
  rw [split]
  linarith only [b]

theorem quiet_credit (i : I) (small : E.freq i < θ)
    (ht : θ ∈ Icc (0 : ℝ) 1) (h : Ready n.p θ K (width E.swap θ) A B) :
    (E.cond i).expect (fun j => paid E θ K A B (i,j)) ≤ payment A.rate (E.freq i) :=
  QuietSide.credit_bound E i small ht h.toQuietSide

theorem row_payment (i : I) (ht : θ ∈ Icc n.p (1 - n.p))
    (h : Ready n.p θ K (width E.swap θ) A B) :
    mark E θ i * A.lower + (E.cond i).expect (fun j => paid E θ K A B (i,j)) ≤
      payment A.rate (E.freq i) := by
  rcases le_or_gt θ (E.freq i) with large|small
  · have c := marked_credit E i large ht h.rate h.marked
    simp only [mark,paid,large,↓reduceIte,one_mul,ProbDist.expect,mul_neg,
      Finset.sum_neg_distrib] at c ⊢
    linarith only [c]
  rw [mark,ite_eq_right (not_le.mpr small),zero_mul,zero_add]
  exact quiet_credit E i small ⟨n.pos.le.trans ht.1,by linarith [ht.2,n.pos]⟩ h

theorem axis_payment (ht : θ ∈ Icc n.p (1 - n.p)) (h : Ready n.p θ K (width E.swap θ) A B) :
    width E θ * A.lower + E.P.expect (paid E θ K A B) ≤ E.rowEntropy + A.rate * E.singleton := by
  have a := E.x.marginal.p.expect_mono fun i => row_payment E i ht h
  simp only [payment,ProbDist.expect_add,ProbDist.expect_mul_const,ProbDist.expect_const_mul] at a
  rw [RareEvent.mean_row]
  exact a

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
