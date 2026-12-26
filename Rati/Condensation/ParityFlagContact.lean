/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSupport
import Rati.Condensation.ParityFlagClearance

/-!
# An explicit test at stationary prices

The price of an intersection is its agreement price less one full
column charge. Strict scalar margins supply a common positive slack,
so the same test proves the lower bound and recognizes equality.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
open Real Set Rati.Learning

open Priority

def per (u : ℝ) := binEntropy u / u
def toll (r g x : ℝ) := r * g * per (g * x)
def combined (K x y r s g : ℝ) :=
  g * (K + log g + quote K s x g + quote K r y g)

def reserveFee (b c x y ζ ν : ℝ) :=
  let d := c*c / (2*ζ^2)
  (2*ζ - (x+y-b*x*y)) * d - 0.6932*b - ν*b*x*y - x*y*(d-ν)^2/2

/-- Exact cell-price tests for a proposed contact with the priority
cost. H is a bound on the difference of the two rebate rates. -/
structure Pass (p θ c x y α β ζ ν H : ℝ) : Prop where
  cut : θ ∈ Icc (1 / 2 : ℝ) (1 - p)
  cap : c ∈ Icc (1 / 2 : ℝ) 1
  smallX : 2 * (1 - p) * x < 1 - c
  smallY : 2 * (1 - p) * y < 1 - c
  first : 0 < α
  second : 0 < β
  tangent : 0 < ζ
  extra : 0 ≤ ν
  var : 0 ≤ H
  diff : toll β (2*(1-p)) x - H < toll α (2*(1-p)) y
  triple : 3 * H ≤ toll β (2*(1-p)) x
  row : 2 * H ≤ α * (2*(1-p))
  col : 2 * H ≤ β * (2*(1-p))
  rows : let k := 1 + log (silence p x y)
         Clearance p θ c y α (quote k β x (2*p)) (quote k β x (2*(1-p)))
  cols : let k := 1 + log (silence p x y)
         Clearance p θ c x β (quote k α y (2*p)) (quote k α y (2*(1-p)))
  base : 1 + log (silence p x y) + log (2*(1-p)) + x * y * ν <
    secant α θ (2*(1-p)*y) + secant β θ (2*(1-p)*x)
  zero : let b := 2*(1-p)
         2 * H < combined (1 + log (silence p x y)) x y α β b - toll β b x
  off : let b := 2*(1-p)
        let k := 1 + log (silence p x y)
        combined k x y α β (2*p) + 2*H < combined k x y α β b - toll β b x
  fee : let b := 2*(1-p)
        toll β b x + 2 * H < reserveFee b c x y ζ ν

variable {n : Noise} {θ c x y α β ζ ν H K : ℝ}

theorem toll_eq {g : ℝ} (hg : 0 < g) (hx : 0 < x) :
    x * toll α g x = α * binEntropy (g * x) := by
  unfold toll per
  field_simp

private theorem room {a b d e f : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ a ∧ ε ≤ b ∧ ε ≤ d ∧ ε ≤ e ∧ ε ≤ f := by
  have h := lt_min ha (lt_min hb (lt_min hd (lt_min he hf)))
  exact ⟨_,h,by simpa only [le_min_iff] using (le_refl _ : _ ≤ min a (min b (min d (min e f))))⟩

theorem Pass.margins (h : Pass n.p θ c x y α β ζ ν H)
    (tan : K = 1 + log (silence n.p x y)) :
    let b := 2*(1-n.p)
    let τ := toll β b x
    let A := prices n.p θ K x y α β
    let B := prices n.p θ K y x β α
    ∃ ε : ℝ, 0 < ε ∧ τ - H + ε ≤ toll α b y ∧
      Intersection n.p K (combined K x y α β b - τ) τ (2*H+ε) (reserveFee b c x y ζ ν)
        (x*y*ν+ε) A B := by
  subst K
  obtain ⟨ε,pos,d,b,z,o,f⟩ := room (sub_pos.mpr h.diff) (sub_pos.mpr h.base)
    (sub_pos.mpr h.zero) (sub_pos.mpr h.off) (sub_pos.mpr h.fee)
  refine ⟨ε,pos,by linarith only [d],?_⟩
  simp only [combined] at z o
  constructor <;> simp only [combined,prices] <;> linarith only [b,z,o,f]

theorem Pass.result {I J S : Type} [Fintype I] [Fintype J] [Finite S]
    (F : Marked n I J S θ c) (h : Pass n.p θ c F.x F.y α β ζ ν H)
    (station : Stationary n F.x F.y α β) (hx : F.x ≤ 1 / 4) (hy : F.y ≤ 1 / 4)
    (hm : F.E.mass ≤ 0.31) (order : F.billed ≤ F.swap.billed)
    (cheap : Axis.cost n F.T.x F.T.y F.T.s ≤ pinScore n) : LocalTable F.T.s := by
  let b := 2 * (1-n.p)
  let M := silence n.p F.x F.y
  let k := 1 + log M
  let A := prices n.p θ k F.x F.y α β
  let B := prices n.p θ k F.y F.x β α
  let τ := toll β b F.x
  let f : Fund := ⟨M,k,0,ζ,c*c/(2*ζ^2),ν⟩
  have hp : n.p ∈ Ioo (0:ℝ) (1/2) := ⟨n.pos,n.small⟩
  have pp : n.p ∈ Ioo (0:ℝ) 1 := ⟨n.pos,by linarith only [n.small]⟩
  have bp := mul_pos two_pos (sub_pos.mpr pp.2)
  have tx : Touch n.p k F.x B.rate A := prices_touch pp F.left
  have ty : Touch n.p k F.y A.rate B := prices_touch pp F.right
  have lt : θ ≤ 1 := by linarith only [h.cut.2,n.pos]
  have xc : b * F.x < θ := by unfold b; linarith only [h.smallX,h.cut.1,h.cap.1]
  have yc : b * F.y < θ := by unfold b; linarith only [h.smallY,h.cut.1,h.cap.1]
  have sideA : QuietSide n.p θ k F.y A B := quiet hp lt F.right yc h.first.le rfl ty
  have sideB : QuietSide n.p θ k F.x B A := quiet hp lt F.left xc h.second.le rfl tx
  obtain ⟨ε,pos,loss,both⟩ := h.margins (K := k) rfl
  have hit := toll_eq (α := β) bp F.left
  refine F.support (U := combined k F.x F.y α β b - τ) (τ := τ) (f := f)
    (L := F.x * F.y * ν) (Q := reserveFee b c F.x F.y ζ ν) (δ := H)
    ?_ hm (.inl order) cheap hx hy pos h.first h.second rfl rfl tx ty hit
    (sub_add_cancel _ _).symm (by linarith only [h.smallX]) station
  refine ⟨⟨n.small.le.trans h.cut.1,h.cut.2⟩,h.cap,pos.le,h.var,h.triple,sideA,sideB,?_,?_,both,?_⟩
  · have r : Clearance n.p θ c F.y A.rate A.off A.on := h.rows
    exact r.rebate h.first.le hp h.cap F.right.le h.smallY.le
      (prices_order hp F.left (xc.le.trans lt) h.second.le) tx.price
      ((mul_le_mul_of_nonneg_left loss F.right.le).trans_eq (toll_eq bp F.right))
      h.row (by unfold τ b; linarith only [h.triple,pos])
  · have r : Clearance n.p θ c F.x B.rate B.off B.on := h.cols
    exact r.rebate h.second.le hp h.cap F.left.le h.smallX.le
      (prices_order hp F.right (yc.le.trans lt) h.first.le) ty.price hit.le
      h.col (by unfold τ b; linarith only [h.triple,h.var])
  have mass : M ∈ Ioc (0:ℝ) 1 := by
    unfold M silence
    constructor
    · linarith only [hx,hy,mul_pos (mul_pos bp F.left) F.right]
    linarith only [F.left,mul_le_mul_of_nonneg_right (xc.le.trans lt) F.right.le]
  refine ⟨by norm_num,mass,le_rfl,le_rfl,by simp [f,k,M],by simp [f,k],
    h.tangent,rfl,h.extra,le_rfl,?_⟩
  simp only [reserveFee,f,M,silence,b]
  exact le_of_eq (by ring)

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Contact
