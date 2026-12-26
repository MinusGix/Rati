/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagEnclosure

/-!
# Interval bounds for the stationary prices

Use the small corrections to enclose the two marginal gains, then solve
the two triangular stationarity equations. Positivity of the denominators
is checked on the entire box.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

open Contact Priority

variable {p X Y U : Bounds} {n : Noise} {x y : ℝ}

def adj (p X : Bounds) :=
  let k := bias p
  let a := low p
  let b := high p
  (1+k*k)*X + a/2*quadratic (a*X) + b/2*quadratic (b*X)

def inc (p X Y : Bounds) :=
  let k := bias p
  let a := low p
  let b := high p
  let u := 1-b*X
  (-cost b)*X + k*k*Y - b*k*X*Y +
    a/2*quadratic (a*Y) + b*(1/2-X)*quadratic (b*Y) -
    u*signed (Y-k*X/u) Y

def slope (p X : Bounds) := -lg X - info p - adj p X
def rise (p X : Bounds) := high p * (lg (1-high p*X) - lg (high p*X))
def bill (p X : Bounds) := bits (high p*X)
def patch (p X G : Bounds) := mean (G*X) - lg G + info p + adj p X

variable (h : Bound p n.p) (hp : Half p) (tx : Bound X x) (hx : Thin X)
include h hp tx hx

theorem adj_spec : Bound (adj p X) (adjustment n x) := by
  rw [adjustment_eq]
  have l := low_spec h
  have r := high_spec h
  exact (((one.add (bias_spec h).sq).mul tx).add
    (l.half.mul ((l.mul tx).quadratic (hp.low.mul hx tx.order)))).add
      (r.half.mul ((r.mul tx).quadratic (hp.high.mul hx tx.order)))

theorem inc_spec (ty : Bound Y y) (hy : Thin Y) : Bound (inc p X Y) (increment n x y) := by
  have l := low_spec h
  have r := high_spec h
  have k := bias_spec h
  have t := hx.real tx
  have u := hy.real ty
  have o := (hp.high.mul hx tx.order).lt
  have e := one.sub (r.mul tx)
  have z := ty.sub ((k.mul tx).div e (miss o))
  have q := miss_pos n (show x ∈ Icc (0:ℝ) (1/4) from ⟨t.1.le,t.2⟩)
  have w := z.signed hy.half ty.order ((sub_le_self _
    (div_nonneg (mul_nonneg (corr_pos n).le t.1.le) q.le)).trans ty.2)
  rw [increment_eq n ⟨t.1.le,t.2⟩ ⟨u.1.le,u.2⟩]
  have f := (((r.cost hp.unit).neg.mul tx).add (k.sq.mul ty)).sub
    (((r.mul k).mul tx).mul ty)
  have g := l.half.mul ((l.mul ty).quadratic (hp.low.mul hy ty.order))
  have j := (r.mul (one.half.sub tx)).mul ((r.mul ty).quadratic (hp.high.mul hy ty.order))
  exact ((f.add g).add j).sub (e.mul w)

theorem slope_spec : Bound (slope p X) (sideSlope n x) := by
  rw [sideSlope_eq n (tx.pos hx.1)]
  exact ((tx.lg hx.1).neg.sub (info_spec h hp)).sub (adj_spec h hp tx hx)

theorem rise_spec : Bound (rise p X) (markSlope n x) := by
  have v := hp.high.mul hx tx.order
  have t := (high_spec h).mul tx
  exact (high_spec h).mul (((one.sub t).lg (miss v.lt)).sub (t.lg v.1))

theorem bill_spec : Bound (bill p X) (markCost n x) :=
  let t := hp.high.mul hx tx.order
  ((high_spec h).mul tx).bits t.1 t.2

theorem patch_spec {G : Bounds} {g : ℝ} (tg : Bound G g) (dg : Density G) :
    Bound (patch p X G) (Contact.correction n x g) :=
  ((((tg.mul tx).mean (dg.mul hx tx.order)).sub (tg.lg dg.1)).add
    (info_spec h hp)).add (adj_spec h hp tx hx)

def rightSlope (p U Y : Bounds) := slope p Y - U*rise p Y
def first (p U Y : Bounds) := (info p + inc p U Y) / rightSlope p U Y
def col (p X Y A : Bounds) := info p + inc p Y X + A*bill p Y
def row (p U Y A : Bounds) := info p + inc p U Y + A*U*rise p Y
def second (p X Y A : Bounds) := col p X Y A / slope p X

variable (ty : Bound Y y) (hy : Thin Y)
    (tu : Bound U (pinMass n)) (hu : Thin U)
    {A B : Bounds} {α β : ℝ}

include ty hy in
theorem col_spec (a : Bound A α) : Bound (col p X Y A) (columnCost n x y α) :=
  ((info_spec h hp).add (inc_spec h hp ty hy tx hx)).add (a.mul (bill_spec h hp ty hy))

omit tx hx in
include ty hy tu hu in
theorem row_spec (a : Bound A α) : Bound (row p U Y A) (rowCost n y α) :=
  ((info_spec h hp).add (inc_spec h hp tu hu ty hy)).add ((a.mul tu).mul (rise_spec h hp ty hy))

include ty hy tu hu in
theorem stationary (l : 0 < (rightSlope p U Y).lo) (r : 0 < (slope p X).lo) :
    ∃ α β, Stationary n x y α β ∧ Bound (first p U Y) α ∧
      Bound (second p X Y (first p U Y)) β := by
  have d := (slope_spec h hp ty hy).sub (tu.mul (rise_spec h hp ty hy))
  have s := slope_spec h hp tx hx
  have a := ((info_spec h hp).add (inc_spec h hp tu hu ty hy)).div d l
  rw [increment,add_sub_cancel] at a
  have b := (col_spec h hp tx hx ty hy a).div s r
  rw [columnCost,increment,add_sub_cancel] at b
  exact ⟨_,_,⟨div_mul_cancel₀ _ (d.pos l).ne',div_mul_cancel₀ _ (s.pos r).ne'⟩,a,b⟩

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
