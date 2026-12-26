/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryDual
import Rati.Condensation.ParityFlagRegions

/-!
# Width certificates for randomized encoders
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

structure Under (t : ℝ) : Prop where
  rare : T.mass ≤ 0.31
  left : T.cost ≤ t
  right : T.swap.cost ≤ t
  joint : T.joint ≤ t

variable {θ K a b D t z U : ℝ} {A B : Side} {T}

theorem Under.flip (h : T.Under t) : T.swap.Under t :=
  ⟨T.swap_mass.trans_le h.rare,h.right,h.left,T.swap_joint.trans_le h.joint⟩

theorem Under.width (h : T.Under t) (half : 1 / 2 ≤ θ) (cut : t ≤ 0.22) :
    T.width θ ∈ Icc (0 : ℝ) (1 / 2) := by
  have b (i) : 1.3 * (T.mark θ i - T.freq i) ≤ entropy (T.line i) := by
    obtain ⟨lo,hi⟩ := T.freq_mem i
    refine le_trans ?_ (show binEntropy (T.freq i) ≤ entropy (T.line i) from freq_le _ _)
    unfold mark
    split
    · have c := binary_chord (sub_nonneg.mpr hi) (by linarith : 1 - T.freq i ≤ 1 / 2)
      rw [binEntropy_one_sub] at c
      linarith only [c,mul_le_mul_of_nonneg_left ln_two.1 (sub_nonneg.mpr hi),hi]
    linarith only [binEntropy_nonneg lo hi,lo]
  have v := T.x.marginal.p.expect_mono b
  rw [ProbDist.expect_const_mul,ProbDist.expect_sub,T.mean_freq] at v
  change 1.3 * (T.width θ - T.mass) ≤ T.cost at v
  exact ⟨T.width_nn θ,by linarith only [v,h.rare,h.left,cut]⟩

theorem Under.required {s f : Bool} (h : T.Under t)
    (ht : θ ∈ Icc (0 : ℝ) 1)
    (flat : T.Flat θ f) (other : T.swap.Flat θ s)
    (u : Binary.Screens f n.p θ K (T.swap.width θ) A B) (g : T.Marked θ A a)
    (v : Binary.Screens s n.p θ K (T.width θ) B A) (k : T.swap.Marked θ B b)
    (base : K + log (2 * (1 - n.p)) ≤ A.base + B.base)
    (l : D ≤ K * T.mass - negMulLog (1 - T.mass))
    (subsidy : T.width θ * a + T.swap.width θ * b ≤ T.room) :
    information n + D + T.width θ * A.lower + T.swap.width θ * B.lower -
        T.P.expect (T.overlap θ K A B) ≤ (1 + A.rate + B.rate) * t := by
  have d := T.dual ht flat other u g v k base l
  linarith only [d,subsidy,h.joint,mul_le_mul_of_nonneg_left h.left u.rate,
    mul_le_mul_of_nonneg_left h.right v.rate]

variable (T)

def billAt (K : ℝ) (A B : Side) (w : I × J) := T.grid.ratio w *
  (K + log (T.grid.ratio w) + T.credit A w + T.credit B w)

theorem overlap_eq (θ K : ℝ) (A B : Side) :
    T.P.expect (T.overlap θ K A B) =
      T.x.marginal.p.expect (fun i => T.y.marginal.p.expect (fun j =>
        T.mark θ i * T.swap.mark θ j * (T.d (i,j) * T.billAt K A B (i,j)))) := by
  simp only [ProbDist.expect,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show T.P (i,j) = T.x.marginal.p i * T.y.marginal.p j * T.grid.ratio (i,j) from rfl]
  unfold overlap billAt
  dsimp only
  ring

theorem bound (θ K U : ℝ) (A B : Side)
    (h : ∀ i j, θ ≤ T.freq i → θ ≤ T.swap.freq j → T.d (i, j) * T.billAt K A B (i, j) ≤ U) :
    T.P.expect (T.overlap θ K A B) ≤ T.width θ * T.swap.width θ * U := by
  rw [overlap_eq,width,← ProbDist.expect_mul_const,← ProbDist.expect_mul_const]
  apply T.x.marginal.p.expect_mono
  intro i
  rw [width,← ProbDist.expect_const_mul,← ProbDist.expect_mul_const]
  apply T.y.marginal.p.expect_mono
  intro j
  unfold mark
  split_ifs with a b <;> simp only [mul_zero,zero_mul,one_mul,mul_one,le_refl]
  exact h i j a b

theorem match_bill {w : I × J} (h : T.x.bit w.1 = T.y.bit w.2) :
    T.billAt K A B w =
      2 * (1 - n.p) * (K + log (2 * (1 - n.p)) + A.on + B.on) := by
  rw [billAt,show T.grid.ratio w = 2*(1-n.p) by simp [RareEvent.ratio,grid,cell,h]; ring]
  simp [credit,h]

theorem miss_bill {w : I × J} (h : T.x.bit w.1 ≠ T.y.bit w.2) :
    T.billAt K A B w = 2 * n.p * (K + log (2 * n.p) + A.off + B.off) := by
  rw [billAt,show T.grid.ratio w = 2*n.p by simp [RareEvent.ratio,grid,cell,h]; ring]
  simp [credit,h]

theorem overlap_le (θ : ℝ) (h : Cover n.p K U A B) :
    T.P.expect (T.overlap θ K A B) ≤ T.width θ * T.swap.width θ * U := by
  refine T.bound _ _ _ _ _ fun i j _ _ => ?_
  refine (mul_le_mul_of_nonneg_left ?_ (T.d_mem (i,j)).1).trans
    (mul_le_of_le_one_left h.nonneg (T.d_mem _).2)
  by_cases e : T.x.bit i = T.y.bit j
  · exact (T.match_bill e).trans_le h.on
  exact (T.miss_bill e).trans_le h.off

theorem exclude (ht : θ ∈ Icc n.p (1 - n.p)) (cheap : T.Under t)
    (h : Separated n.p θ t (information n) (T.width θ) (T.swap.width θ)) : False := by
  obtain ⟨A,B,X,Y,K,D,z,a,b,base,px,py,s,budget,h⟩ := h
  have silent := s T.mass cheap.rare
  obtain ⟨u,v,left,right,gap,off,on⟩ := h.gap
  let U := X.side A u
  let V := Y.side B v
  let miss := 2 * n.p * (K + log (2 * n.p) + U.off + V.off)
  let hit := 2 * (1 - n.p) * (K + log (2 * (1 - n.p)) + U.on + V.on)
  let cost := max 0 (max miss hit)
  have hv : Cover n.p K cost U V :=
    ⟨base,le_max_left _ _,le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  have ok : X.mass * Y.mass * cost < z + u + v := by
    have nn := mul_nonneg h.left.1 h.right.1
    rw [show cost = max 0 (max miss hit) from rfl,mul_max_of_nonneg _ _ nn,
      mul_zero,mul_max_of_nonneg _ _ nn,max_lt_iff,max_lt_iff]
    exact ⟨gap,scaled_fit (h.left.off A u) (h.right.off B v) off,
      scaled_fit (h.left.on A u) (h.right.on B v) on⟩
  have np : n.p ∈ Icc (0 : ℝ) 1 := ⟨n.pos.le,by linarith [n.small]⟩
  have th : θ ∈ Icc (0 : ℝ) 1 := ⟨n.pos.le.trans ht.1,by linarith [ht.2,n.pos]⟩
  have rows : Ready n.p θ K (T.swap.width θ) U V := by
    rw [← py]
    exact to_ready np th h.left h.right a h.rows left
  have cols : Ready n.p θ K (T.width θ) V U := by
    rw [← px]
    exact to_ready np th h.right h.left b h.cols right
  have le := cheap.required th (f := false) (s := false) (by simp [Flat]) (by simp [Flat])
    (ordinary rows.toQuietSide) (T.basic ht rows.rate rows.marked)
    (ordinary cols.toQuietSide) (T.swap.basic ht cols.rate cols.marked) base silent
    (by simpa using T.room_nn)
  have k := T.overlap_le θ hv
  rw [← px,← py,show U.rate = A.rate from rfl,show V.rate = B.rate from rfl] at le
  rw [← px,← py] at k
  have q : u ≤ X.mass * U.lower := h.left.lower left
  have r : v ≤ Y.mass * V.lower := h.right.lower right
  linarith only [budget,le,ok,q,r,k]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
