/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryTerms
import Rati.Condensation.ParityFlagPriceRange

/-!
# Enclosing the stationary prices on a rectangle

Use the same rational logarithm bounds as the unrestricted converse.
The tests involve only noise and a proposed width. No approximation
to the pinned width or value is required.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Tangent.Mesh
open Rati.Condensation.Bracket Weak.FlagBound.Interval

def gain (p X : Bounds) := info p + inc p X X
def derivative (X : Bounds) := (1-X) * (lg (1-X) - lg X) - Interval.bits X
def firstRate (p X : Bounds) := 2 * gain p X / slope p X
def halfRate (p X : Bounds) := gain p X / derivative X
def extra (X R : Bounds) := R * (1-lg X-2*lg 2) - lg (1-2*X)

def check (p X : Bounds) : Bool :=
  let a := low p
  let b := high p
  let d := firstRate p X
  let r := halfRate p X
  let e := extra X r
  let l := lg 2
  let t := (1+lg b)/2
  decide (0 < p.lo ∧ p.hi ≤ 1/2 ∧ 0 < X.lo ∧ X.hi ≤ 1/4 ∧
    0 < (gain p X).lo ∧ 0 < (slope p X).lo ∧ 0 < (derivative X).lo ∧
    t.hi ≤ (l + d * (l - Interval.bits (b*X))).lo ∧
    t.hi ≤ (l + 2*r * (l - Interval.bits X)).lo ∧
    (d * (1-lg (a*X))).hi ≤ 1.37 ∧
    (d * (1-lg (b*X)) * b).hi ≤ 1.48 ∧
    e.hi ≤ l.lo ∧ (e + lg b).hi ≤ (l + 2*info p).lo)

variable {p X : Bounds} {n : Noise} {x : ℝ}

private theorem deriv_bound (tx : Bound X x) (hx : Thin X) :
    Bound (derivative X) (flatSlope x) :=
  ((one.sub tx).mul (((one.sub tx).lg (miss hx.half.lt)).sub (tx.lg hx.1))).sub
    (tx.bits hx.1 hx.half.2)

private theorem log_bound : Bound (lg 2) (log 2) := two.lg (by decide +kernel)

/-- A successful check covers every real point in the box. -/
theorem sound (w : Window n x) (h : Bound p n.p) (tx : Bound X x) (c : check p X = true) :
    Terms n x := by
  simp only [check,decide_eq_true_eq] at c
  obtain ⟨lp,up,lx,ux,g,d,r,t,u,o,i,j,k⟩ := c
  have hp : Half p := ⟨lp,up⟩
  have hx : Thin X := ⟨lx,ux⟩
  have l := log_bound
  have a : Bound (low p) (2*n.p) := by
    rw [show 2*n.p = 1-corr n by unfold corr; ring]
    exact low_spec h
  have b : Bound (high p) (2*(1-n.p)) := by
    rw [show 2*(1-n.p) = 1+corr n by unfold corr; ring]
    exact high_spec h
  have z := info_spec h hp
  have f : Bound (gain p X) (marginalGain n x x) := by
    have m := z.add (inc_spec h hp tx hx tx hx)
    rw [Contact.increment,add_sub_cancel] at m
    exact m
  have s := slope_spec h hp tx hx
  have v := deriv_bound tx hx
  have y : Bound (firstRate p X) (whole n x) := (two.mul f).div s d
  have q : Bound (halfRate p X) (splitRate n x) := f.div v r
  have ar := hp.low.mul hx tx.order
  have br := hp.high.mul hx tx.order
  have lo := (a.mul tx).lg ar.1
  have hi := (b.mul tx).lg br.1
  have bl := b.lg hp.high.1
  have st := (one.add bl).half
  have m : (2*X).hi < 1 := by
    rw [hi_mul (by decide +kernel) hx.1.le]
    change 2*X.hi < 1
    linarith only [ux]
  have e : Bound (extra X (halfRate p X)) (excess x (splitRate n x)) :=
    (q.mul ((one.sub (tx.lg lx)).sub (two.mul l))).sub
      ((one.sub (two.mul tx)).lg (miss m))
  refine ⟨w,f.pos g,s.pos d,v.pos r,?_,?_,?_,?_,e.le l j,(e.add bl).le (l.add (two.mul z)) k⟩
  · rw [mul_comm x]
    exact st.le (l.add (y.mul (l.sub ((b.mul tx).bits br.1 br.2)))) t
  · exact st.le (l.add ((two.mul q).mul (l.sub (tx.bits lx hx.half.2)))) u
  · rw [mul_comm x]
    have e := (y.mul (one.sub lo)).le (exact_point 1.37) o
    norm_num at e ⊢
    exact e
  rw [mul_comm x]
  have m := ((y.mul (one.sub hi)).mul b).le (exact_point 1.48) i
  norm_num at m ⊢
  exact m

end Tangent.Mesh

end Rati.Condensation.NoisyParity.Masks.Binary
