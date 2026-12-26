/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryCorner
import Rati.Condensation.ParityFlagPrism

/-!
# Pricing the quiet lines of a stochastic table
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

/-- The ordinary test uses the unconditional mass of the marked columns.
If that mass is independent of the bit, the same bound can use the
conditional law of the columns directly. -/
def scale (flat : Bool) (r : ℝ) : ℝ := if flat then 1 else r

def screen (flat : Bool) (θ K y r u : ℝ) (A : Side) :=
  Quiet A.rate A.base θ (y * scale flat r) (y * scale flat r * (K + log r + u - A.base))

structure Screens (flat : Bool) (p θ K y : ℝ) (A B : Side) : Prop where
  rate : 0 ≤ A.rate
  base : 0 ≤ residual A.rate A.base θ
  off : screen flat θ K y (2 * p) B.off A
  on : screen flat θ K y (2 * (1 - p)) B.on A

variable {θ K x y p : ℝ} {flat : Bool} {A B : Side}

theorem ordinary (h : QuietSide p θ K y A B) : Screens false p θ K y A B :=
  ⟨h.rate,h.base,h.off,h.on⟩

theorem screen_scaled {r u d : ℝ} (h : screen flat θ K y r u A) (hr : 0 ≤ A.rate)
    (ht : θ ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ residual A.rate A.base θ)
    (hd : d ∈ Icc (0 : ℝ) 1) :
    Quiet A.rate A.base θ (y * (scale flat r * d))
      (y * (scale flat r * d * (K + log r + u - A.base))) := by
  have m : Mix d (1-d) := ⟨hd.1,sub_nonneg.mpr hd.2,by ring⟩
  convert Quiet.mix m hr ht.2 h (Quiet.zero ht.1 hb) using 1 <;> ring

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

def mark (θ : ℝ) (i : I) : ℝ := if θ ≤ T.freq i then 1 else 0

def width (θ : ℝ) := T.x.marginal.p.expect (T.mark θ)

def Flat (θ : ℝ) (flat : Bool) := flat = true →
  ∀ i, (T.grid.cond i).expect (T.swap.mark θ) = T.swap.width θ

def credit (A : Side) (w : I × J) :=
  if T.x.bit w.1 = T.y.bit w.2 then A.on else A.off

def paid (θ K : ℝ) (A B : Side) (w : I × J) :=
  if θ ≤ T.freq w.1 then -(T.d w * T.credit A w)
  else T.d w * (A.base + T.swap.mark θ w.2 *
    (K + log (T.grid.ratio w) + T.credit B w - A.base))

theorem mark_mem (θ : ℝ) (i : I) : T.mark θ i ∈ Icc (0 : ℝ) 1 := by
  unfold mark
  split <;> simp

theorem width_nn (θ : ℝ) : 0 ≤ T.width θ := mean_nonneg _ fun i => (T.mark_mem θ i).1

theorem quiet (i : I) (small : T.freq i < θ)
    (ht : θ ∈ Icc (0 : ℝ) 1) (f : T.Flat θ flat)
    (h : Screens flat n.p θ K (T.swap.width θ) A B) :
    (T.grid.cond i).expect (fun j => T.paid θ K A B (i, j)) ≤ payment A.rate (T.freq i) := by
  let μ : Law J := if flat then ⟨T.grid.cond i,fun j =>
    mul_pos (T.y.marginal.pos j) (T.grid.ratio_pos (i,j))⟩ else T.y.marginal
  let g (j : J) := scale flat (T.grid.ratio (i,j)) * T.d (i,j)
  let v (j : J) := g j * (K + log (T.grid.ratio (i,j)) + T.credit B (i,j) - A.base)
  have w : μ.p.expect (T.swap.mark θ) = T.swap.width θ := by
    cases flat
    · rfl
    exact f rfl i
  have sum (j) : μ.p j * g j = T.grid.cond i j * T.d (i,j) := by
    cases flat <;> simp [μ,g,scale,RareEvent.cond_eq,mul_assoc,grid]
  have eq : μ.p.expect g = T.freq i := by
    rw [← T.cond_d]
    exact Finset.sum_congr rfl (fun j _ => sum j)
  have nn (j) : 0 ≤ g j := by
    apply mul_nonneg _ (T.d_mem _).1
    cases flat
    · exact (T.grid.ratio_pos _).le
    exact zero_le_one
  have b (j : J) : Quiet A.rate A.base θ (μ.p.expect (T.swap.mark θ) * g j)
      (μ.p.expect (T.swap.mark θ) * v j) := by
    rw [w]
    unfold v g credit
    split
    · rename_i a
      rw [show T.grid.ratio (i,j) = 2 * (1-n.p) by simp [RareEvent.ratio,grid,cell,a]; ring]
      exact screen_scaled h.on h.rate ht h.base (T.d_mem _)
    rename_i a
    rw [show T.grid.ratio (i,j) = 2 * n.p by simp [RareEvent.ratio,grid,cell,a]; ring]
    exact screen_scaled h.off h.rate ht h.base (T.d_mem _)
  have k := quiet_sum μ (T.swap.mark θ) g v (T.swap.mark_mem θ) nn h.rate ht h.base
    (eq.trans_le small.le) b
  have e : (T.grid.cond i).expect (fun j => T.paid θ K A B (i,j)) =
      A.base * T.freq i + μ.p.expect (fun j => T.swap.mark θ j * v j) := by
    rw [← eq,← ProbDist.expect_const_mul,← ProbDist.expect_add]
    apply Finset.sum_congr rfl
    intro j _
    simp only [paid,not_le.mpr small,↓reduceIte,v]
    linear_combination
      -(A.base + T.swap.mark θ j * (K + log (T.grid.ratio (i,j)) + T.credit B (i,j) -
        A.base)) * sum j
  rw [eq,FlagBound.residual] at k
  linarith only [k,e]

theorem split_credit (i : I) (A : Side) :
    ∃ u ∈ Icc (0 : ℝ) n.p, ∃ v ∈ Icc (0 : ℝ) (1 - n.p), u + v = T.freq i ∧
      (T.grid.cond i).expect (fun j => T.d (i,j) * T.credit A (i,j)) = u * A.off + v * A.on := by
  let g (j : J) : ℝ := if T.x.bit i = T.y.bit j then 1 else 0
  let v (j : J) := g j * T.d (i,j)
  let u (j : J) := (1 - g j) * T.d (i,j)
  have hg (j) : g j ∈ Icc (0 : ℝ) 1 := by unfold g; split <;> simp
  have up : (T.grid.cond i).expect u ∈ Icc (0 : ℝ) n.p := by
    refine ⟨mean_nonneg _ (fun j => mul_nonneg (sub_nonneg.mpr (hg j).2)
      (T.d_mem (i,j)).1),?_⟩
    apply le_trans ((T.grid.cond i).expect_mono (g := fun j => 1 - g j) fun j =>
      mul_le_of_le_one_right (sub_nonneg.mpr (hg j).2) (T.d_mem (i,j)).2)
    rw [ProbDist.expect_sub,ProbDist.expect_const,
      show (T.grid.cond i).expect g = _ from agreements T.grid i]
    linarith
  have vp : (T.grid.cond i).expect v ∈ Icc (0 : ℝ) (1 - n.p) :=
    ⟨mean_nonneg _ (fun j => mul_nonneg (hg j).1 (T.d_mem (i,j)).1),
      ((T.grid.cond i).expect_mono (g := g) fun j => mul_le_of_le_one_right
        (hg j).1 (T.d_mem (i,j)).2).trans_eq (agreements T.grid i)⟩
  have sum : (T.grid.cond i).expect u + (T.grid.cond i).expect v = T.freq i := by
    rw [← ProbDist.expect_add,← T.cond_d]
    apply congrArg (T.grid.cond i).expect
    funext j
    dsimp [u,v]
    ring
  have eq (j : J) : T.d (i,j) * T.credit A (i,j) = u j * A.off + v j * A.on := by
    unfold credit u v g
    dsimp only
    split <;> ring
  simp only [eq,ProbDist.expect_add,ProbDist.expect_mul_const]
  exact ⟨_,up,_,vp,sum,rfl⟩

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
