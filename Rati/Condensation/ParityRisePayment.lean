/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiseCharge

/-!
# Joint cost with a separate budget for agreeing bits

Use the same dual prices as in the unrestricted parity bound, adding
a charge to quiet rows for rare outcomes on agreements.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Rise
open Real Set Weak Weak.FlagBound Rati.Learning

open Cells

variable {n : Noise} {I J : Type} [Fintype I] [Fintype J]
  (E : RareEvent n I J) {θ K U g z a b D t : ℝ} {A B : Side} {f : I × J → ℝ}

/-- The extra payment is only available on agreeing bits in quiet
rows. A marked column then gives up b of its usual credit. -/
def reduce (B : Side) (b : ℝ) : Side := { B with on := B.on - b }

theorem cell_bound (h : Cover n.p K U A { B with base := B.base + a })
    (off : K + log (2 * n.p) ≤ A.base + B.base) (θ b : ℝ) (w : I × J) :
    log (E.ratio w) + K * E.d w - correction E θ U w ≤
      (1 - E.d w) * log (E.ratio w) + paid E θ K A (reduce B b) w +
        paid E.swap θ K B A w.swap + bill E θ a b w := by
  have l : K + log (E.ratio w) ≤ A.base + B.base + agree E w * a := by
    unfold agree
    split
    · rename_i eq
      rw [show E.ratio w = 2 * (1-n.p) by simp [RareEvent.ratio,cell,eq]; ring]
      simpa only [one_mul,add_assoc] using h.base
    rename_i ne
    rw [show E.ratio w = 2 * n.p by simp [RareEvent.ratio,cell,ne]; ring,zero_mul,add_zero]
    exact off
  have d := mul_le_mul_of_nonneg_left l (E.d_mem w).1
  have k := overlap E h w
  simp only [paid,correction,bill,FlagBound.mark,credit_swap,RareEvent.ratio_swap,
    Prod.fst_swap,Prod.snd_swap,show E.swap.d w.swap = E.d w by rfl,
    show E.swap.swap = E by rfl]
  simp only [credit,reduce,agree] at d k ⊢
  split_ifs at d k ⊢ <;> linarith only [d,k]

theorem combined (h : Cover n.p K U A { B with base := B.base + a })
    (off : K + log (2 * n.p) ≤ A.base + B.base) (θ b : ℝ) :
    information n + K * E.mass - width E θ * width E.swap θ * U ≤
    E.P.expect (fun w => (1 - E.d w) * log (E.ratio w)) +
      E.P.expect (paid E θ K A (reduce B b)) + E.swap.P.expect (paid E.swap θ K B A) +
      E.P.expect (bill E θ a b) := by
  have r := E.P.expect_mono (cell_bound E h off θ b)
  rw [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,E.mean_info,
    mean_correction,ProbDist.expect_add,ProbDist.expect_add,ProbDist.expect_add] at r
  rw [RareEvent.mean_swap]
  exact r

/-- The two usual singleton payments and a budget g times the
surprise incurred on agreements cover the full cost. -/
theorem necessary (ht : θ ∈ Icc n.p (1 - n.p))
    (s : D ≤ K * E.mass - negMulLog (1 - E.mass))
    (rows : Ready n.p θ K (width E.swap θ) A (reduce B b))
    (cols : Ready n.p θ K (width E θ) B A)
    (h : Cover n.p K U A { B with base := B.base + a })
    (off : K + log (2 * n.p) ≤ A.base + B.base)
    (r : Rates θ z g a b) (hy : 2 * width E.swap θ ≤ z) (hf : Pays E f)
    (l : E.singleton ≤ t) (m : E.swap.singleton ≤ t) (c : contribution E.retained ≤ t) :
    information n + D + width E θ * A.lower + width E.swap θ * B.lower -
      width E θ * width E.swap θ * U ≤
        (1 + A.rate + B.rate) * t + g * E.P.expect (fun w => agree E w * f w) := by
  rw [RareEvent.retained_entropy] at c
  have v := axis_payment E.swap ht cols
  change width E.swap θ * B.lower + E.swap.P.expect (paid E.swap θ K B A) ≤
    E.swap.rowEntropy + B.rate * E.swap.singleton at v
  have u := total_bill E r (by linarith only [ht.2,n.pos]) hy hf
  linarith only [c,s,v,u,combined E h off θ b,axis_payment E ht rows,
    mul_le_mul_of_nonneg_left l rows.rate,mul_le_mul_of_nonneg_left m cols.rate]

variable {X Y : Bid} {P Q : Tariff}

private theorem ready (hp : n.p ∈ Icc (0 : ℝ) 1) (ht : θ ∈ Icc (0 : ℝ) 1)
    {R S : ℝ} (hx : X.Valid) (hy : Y.Valid) (p : P.Valid θ)
    (s : Screens n.p θ K P Y (K - b)) (c : Corners n.p θ P.rate X.mass X.off X.on R) :
    Ready n.p θ K Y.mass (X.side P R) (reduce (Y.side Q S) b) := by
  refine ⟨⟨p.1,p.2,?_,?_⟩,hx.corners hp ht p.1 c⟩
  · have eq : Y.mass * (2 * n.p) * (K + log (2 * n.p) + (Y.side Q S).off - P.base) =
        2 * n.p * (Y.mass * (K + log (2 * n.p) - P.base) + Y.off) := by
      linarith only [congrArg (fun x => 2 * n.p*x) (hy.off Q S)]
    simp only [reduce,show (X.side P R).base = P.base from rfl,eq]
    exact s.1
  have eq : Y.mass * (2 * (1 - n.p)) *
        (K + log (2 * (1 - n.p)) + ((Y.side Q S).on - b) - P.base) =
      2 * (1 - n.p) * (Y.mass * (K - b + log (2 * (1 - n.p)) - P.base) + Y.on) := by
    linarith only [congrArg (fun x => 2 * (1 - n.p)*x) (hy.on Q S)]
  simp only [reduce,show (X.side P R).base = P.base from rfl,eq]
  exact s.2

theorem charge_lower {w : ℝ}
    (ht : θ ∈ Icc n.p (1 - n.p)) (p : P.Valid θ) (q : Q.Valid θ)
    (off : K + log (2 * n.p) ≤ P.base + Q.base)
    (base : K + log (2 * (1 - n.p)) ≤ P.base + Q.base + a)
    (px : X.mass = width E θ) (py : Y.mass = width E.swap θ)
    (silent : D ≤ K * E.mass - negMulLog (1 - E.mass))
    (budget : w ≤ information n + D - (1 + P.rate + Q.rate) * t - g * 0.08)
    (h : Point n.p θ K P Q X Y w (K - b)) (r : Rates θ z g a b)
    (hy : 2 * Y.mass ≤ z) (hf : Pays E f)
    (l : E.singleton ≤ t) (m : E.swap.singleton ≤ t) (c : contribution E.retained ≤ t) :
    0.08 < E.P.expect (fun v => agree E v * f v) := by
  obtain ⟨u,v,left,right,gap,miss,hit⟩ := h.gap
  let L := X.side P u
  let R := Y.side Q v
  let k := 2 * n.p * (K + log (2 * n.p) + L.off + R.off)
  let j := 2 * (1-n.p) * (K + log (2 * (1 - n.p)) + L.on + R.on)
  let cost := max 0 (max k j)
  have hv : Cover n.p K cost L { R with base := R.base + a } :=
    ⟨by rw [← add_assoc]; exact base,le_max_left _ _,le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  have ok : X.mass * Y.mass * cost < w + u + v := by
    have nn := mul_nonneg h.left.1 h.right.1
    rw [show cost = max 0 (max k j) from rfl,mul_max_of_nonneg _ _ nn,
      mul_zero,mul_max_of_nonneg _ _ nn,max_lt_iff,max_lt_iff]
    exact ⟨gap,scaled_fit (h.left.off P u) (h.right.off Q v) miss,
      scaled_fit (h.left.on P u) (h.right.on Q v) hit⟩
  have np : n.p ∈ Icc (0 : ℝ) 1 := ⟨n.pos.le,by linarith [n.small]⟩
  have th : θ ∈ Icc (0 : ℝ) 1 := ⟨n.pos.le.trans ht.1,by linarith [ht.2,n.pos]⟩
  have rows : Ready n.p θ K (width E.swap θ) L (reduce R b) := by
    rw [← py]
    exact ready np th h.left h.right p h.rows left
  have cols : Ready n.p θ K (width E θ) R L := by
    rw [← px]
    exact to_ready np th h.right h.left q h.cols right
  rw [py] at hy
  have le := necessary E ht silent rows cols hv off r hy hf l m c
  rw [← px,← py,show L.rate = P.rate from rfl,show R.rate = Q.rate from rfl] at le
  have low : u ≤ X.mass * L.lower := h.left.lower left
  have high : v ≤ Y.mass * R.lower := h.right.lower right
  by_contra! cheap
  linarith only [budget,le,ok,low,high,mul_le_mul_of_nonneg_left cheap r.nonneg]

end Rati.Condensation.NoisyParity.Masks.Rise
