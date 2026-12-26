/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagDual

/-!
# A strict certificate at two flag probabilities

Store each pair of cell credits multiplied by the probability of
its flag. At zero width both credits vanish. The conditions then
interpolate in either width including at zero. The same prices will
also work between two noise endpoints.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Cells

/-- Singleton entropy multiplier and uniform price off the flags. -/
structure Tariff where
  rate : ℝ
  base : ℝ

/-- Flag probability and the two scaled announcement credits. -/
structure Bid where
  mass : ℝ
  off : ℝ
  on : ℝ

def Bid.Valid (X : Bid) := 0 ≤ X.mass ∧ (X.mass = 0 → X.off = 0 ∧ X.on = 0)

def Bid.side (X : Bid) (A : Tariff) (R : ℝ) : Side :=
  ⟨A.rate,A.base,X.off / X.mass,X.on / X.mass,R / X.mass⟩

def Tariff.Valid (A : Tariff) (θ : ℝ) :=
  0 ≤ A.rate ∧ 0 ≤ residual A.rate A.base θ

/-- Test one of the two densities on the unmarked part. -/
def Allows (θ K : ℝ) (A : Tariff) (g x a : ℝ) :=
  Quiet A.rate A.base θ (x * g) (g * (x * (K + log g - A.base) + a))

/-- The agreement price may be lowered when a separate budget covers
part of the cost on agreeing bits. It defaults to the ordinary price. -/
def Screens (p θ K : ℝ) (A : Tariff) (X : Bid) (on : ℝ := K) :=
  Allows θ K A (2 * p) X.mass X.off ∧
  Allows θ on A (2 * (1 - p)) X.mass X.on

/-- An upper bound for the cost of collisions at one density. -/
def Fits (K g x y a b z : ℝ) :=
  g * (y * a + x * b + x * y * (K + log g)) < z

/-- A strict positive margin. Here z includes the tangent intercept,
report information and the deduction for the three budgets. -/
structure Point (p θ K : ℝ) (A B : Tariff) (X Y : Bid) (z : ℝ)
    (rowOn : ℝ := K) (colOn : ℝ := K) : Prop where
  left : X.Valid
  right : Y.Valid
  rows : Screens p θ K A Y rowOn
  cols : Screens p θ K B X colOn
  gap : ∃ R S, Corners p θ A.rate X.mass X.off X.on R ∧
    Corners p θ B.rate Y.mass Y.off Y.on S ∧ 0 < z + R + S ∧
    Fits K (2 * p) X.mass Y.mass X.off Y.off (z + R + S) ∧
    Fits K (2 * (1 - p)) X.mass Y.mass X.on Y.on (z + R + S)

variable {X Y : Bid} {A B : Tariff} {p θ K z R S : ℝ}

theorem Point.flip {L M : ℝ} (h : Point p θ K A B X Y z L M) : Point p θ K B A Y X z M L := by
  obtain ⟨r,s,c,d,u,v,w⟩ := h.gap
  refine ⟨h.right,h.left,h.cols,h.rows,s,r,d,c,by linarith only [u],?_⟩
  unfold Fits at *
  constructor <;> linarith only [v,w]

theorem Bid.Valid.off (h : X.Valid) (A : Tariff) (R : ℝ) :
    X.mass * (X.side A R).off = X.off := by
  rcases h.1.eq_or_lt with e|pos
  · rw [← e,zero_mul,(h.2 e.symm).1]
  exact mul_div_cancel₀ _ pos.ne'

theorem Bid.Valid.on (h : X.Valid) (A : Tariff) (R : ℝ) :
    X.mass * (X.side A R).on = X.on := by
  rcases h.1.eq_or_lt with e|pos
  · rw [← e,zero_mul,(h.2 e.symm).2]
  exact mul_div_cancel₀ _ pos.ne'

theorem Bid.Valid.lower (h : X.Valid) (c : Corners p θ A.rate X.mass X.off X.on R) :
    R ≤ X.mass * (X.side A R).lower := by
  rcases h.1.eq_or_lt with e|pos
  · rw [← e,zero_mul]
    simpa only [(h.2 e.symm).1,(h.2 e.symm).2,mul_zero,add_zero] using c.1
  exact (mul_div_cancel₀ _ pos.ne').ge

theorem Bid.Valid.corners (h : X.Valid) (hp : p ∈ Icc (0 : ℝ) 1)
    (ht : θ ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ A.rate)
    (c : Corners p θ A.rate X.mass X.off X.on R) :
    Corners p θ (X.side A R).rate 1 (X.side A R).off (X.side A R).on (X.side A R).lower := by
  rcases h.1.eq_or_lt with e|pos
  · have nz {d : ℝ} (a : d ∈ Icc (0 : ℝ) 1) : 0 ≤ payment A.rate d :=
      add_nonneg (negMulLog_nonneg (sub_nonneg.mpr a.2) (sub_le_self _ a.1))
        (mul_nonneg hr (binEntropy_nonneg a.1 a.2))
    have np : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
    simp [Corners,Bid.side,← e,nz np,nz ht]
  obtain ⟨a,b,d,e⟩ := c
  simp only [Corners,Bid.side,one_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> apply (div_le_iff₀ pos).mpr <;> field_simp <;>
    linarith only [a,b,d,e]

theorem to_quiet (hy : Y.Valid) (a : A.Valid θ)
    (s : Screens p θ K A Y) :
    QuietSide p θ K Y.mass (X.side A R) (Y.side B S) := by
  refine ⟨a.1,a.2,?_,?_⟩
  · have eq : Y.mass * (2 * p) * (K + log (2 * p) + (Y.side B S).off - A.base) =
        2 * p * (Y.mass * (K + log (2 * p) - A.base) + Y.off) := by
      linarith only [congrArg (fun x => 2 * p * x) (hy.off B S)]
    rw [show (X.side A R).base = A.base from rfl,eq]
    exact s.1
  have eq : Y.mass * (2 * (1 - p)) *
        (K + log (2 * (1 - p)) + (Y.side B S).on - A.base) =
      2 * (1 - p) * (Y.mass * (K + log (2 * (1 - p)) - A.base) + Y.on) := by
    linarith only [congrArg (fun x => 2 * (1 - p) * x) (hy.on B S)]
  rw [show (X.side A R).base = A.base from rfl,eq]
  exact s.2

theorem to_ready (hp : p ∈ Icc (0 : ℝ) 1) (ht : θ ∈ Icc (0 : ℝ) 1)
    (hx : X.Valid) (hy : Y.Valid) (a : A.Valid θ)
    (s : Screens p θ K A Y) (c : Corners p θ A.rate X.mass X.off X.on R) :
    Ready p θ K Y.mass (X.side A R) (Y.side B S) :=
  ⟨to_quiet hy a s, hx.corners hp ht a.1 c⟩

theorem scaled_fit {x y g u v a b t : ℝ} (e : x * u = a) (f : y * v = b)
    (h : Fits K g x y a b t) : x * y * (g * (K + log g + u + v)) < t := by
  unfold Fits at h
  linarith only [h,congrArg (fun i => y * g * i) e,congrArg (fun i => x * g * i) f]

theorem Point.exclude {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)
    {t D : ℝ} (ht : θ ∈ Icc n.p (1 - n.p)) (a : A.Valid θ) (b : B.Valid θ)
    (base : K + log (2 * (1 - n.p)) ≤ A.base + B.base)
    (px : X.mass = width E θ) (py : Y.mass = width E.swap θ)
    (silent : D ≤ K * E.mass - negMulLog (1 - E.mass))
    (budget : z ≤ information n + D - (1 + A.rate + B.rate) * t)
    (h : Point n.p θ K A B X Y z)
    (l : E.singleton ≤ t) (r : E.swap.singleton ≤ t)
    (c : contribution E.retained ≤ t) : False := by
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
  have rows : Ready n.p θ K (width E.swap θ) U V := by
    rw [← py]
    exact to_ready np th h.left h.right a h.rows left
  have cols : Ready n.p θ K (width E θ) V U := by
    rw [← px]
    exact to_ready np th h.right h.left b h.cols right
  have le := necessary E ht silent rows cols hv l r c
  rw [← px,← py,show U.rate = A.rate from rfl,show V.rate = B.rate from rfl] at le
  have q : u ≤ X.mass * U.lower := h.left.lower left
  have s : v ≤ Y.mass * V.lower := h.right.lower right
  linarith only [budget,le,ok,q,s]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
