/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPriceRange

/-!
# Enclosing the collision comparisons

All three expressions are evaluated after cancelling the common
information term or replacing a mean cost by the stationary marginal.
This lets the prices vary throughout a box.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

open Contact

def spread (p U X Y A B : Bounds) :=
  let b := high p
  inc p Y X - inc p U Y +
    A * (-lg (1-b*Y) + (Y-U)*rise p Y) +
    B * patch p X b - A * patch p Y b

def costPer (p X Y A B : Bounds) := col p X Y A + B * patch p X (high p)

def cubic (b z : Bounds) := b*b*b*(z*z)/2

def changeCost (p U X Y A B : Bounds) :=
  let k := bias p
  let a := low p
  let b := high p
  let h := 2*k
  let d := k*k/6
  let e := cubic b Y
  let l := h*(d-b*X*Y) - cubic b X - e
  l + A*(h*(d-Y)-e) + (h-a)*info p +
    h*(inc p U Y + A*(U*rise p Y + info p + adj p Y)) -
    a*(inc p Y X + A*bill p Y + B*patch p X a)

def price (p K X R S G : Bounds) :=
  mean (G*X) + S + R*patch p X G - K - lg G

def net (p K X Y : Bounds) :=
  let b := high p
  b * (mean (b*X) + mean (b*Y) - K - lg b)

variable {p U X Y A B : Bounds} {n : Noise} {x y α β : ℝ}
  (h : Bound p n.p) (hp : Half p)
  (tx : Bound X x) (hx : Thin X) (ty : Bound Y y) (hy : Thin Y)
  (tu : Bound U (pinMass n)) (hu : Thin U)
  (a : Bound A α) (b : Bound B β)

include h hp tx hx ty hy tu hu a b in
theorem spread_spec : Bound (spread p U X Y A B) (difference n x y α β) := by
  have hi := high_spec h
  have k := (inc_spec h hp ty hy tx hx).sub (inc_spec h hp tu hu ty hy)
  have l := ((one.sub (hi.mul ty)).lg (miss (hp.high.mul hy ty.order).lt)).neg
  have r := k.add (a.mul (l.add ((ty.sub tu).mul (rise_spec h hp ty hy))))
  exact (r.add (b.mul (patch_spec h hp tx hx hi hp.high))).sub
    (a.mul (patch_spec h hp ty hy hi hp.high))

include h hp tx hx ty hy a b in
theorem costPer_spec (stat : Stationary n x y α β) :
    Bound (high p * costPer p X Y A B) (toll β (1+corr n) x) := by
  rw [toll_rate n (add_pos zero_lt_one (corr_pos n)) (tx.pos hx.1),column_rate stat]
  have hi := high_spec h
  exact hi.mul ((col_spec h hp tx hx ty hy a).add
    (b.mul (patch_spec h hp tx hx hi hp.high)))

private theorem cubic_spec {b z : Bounds} {u v : ℝ} (hb : Bound b u) (hz : Bound z v) :
    Bound (cubic b z) (charge u v) := (hb.cube.mul hz.sq).half

include h hp tx hx ty hy tu hu a b in
theorem changeCost_spec : Bound (changeCost p U X Y A B) (contrast n x y α β) := by
  have k := bias_spec h
  have hi := high_spec h
  have lo := low_spec h
  have t := two.mul k
  have d := k.sq.sixth
  have f := info_spec h hp
  have e := cubic_spec hi ty
  have l := ((t.mul (d.sub ((hi.mul tx).mul ty))).sub (cubic_spec hi tx)).sub e
  have r := (l.add (a.mul ((t.mul (d.sub ty)).sub e))).add ((t.sub lo).mul f)
  have m := ((tu.mul (rise_spec h hp ty hy)).add f).add (adj_spec h hp ty hy)
  have u := t.mul ((inc_spec h hp tu hu ty hy).add (a.mul m))
  have v := ((inc_spec h hp ty hy tx hx).add (a.mul (bill_spec h hp ty hy))).add
    (b.mul (patch_spec h hp tx hx lo hp.low))
  exact (r.add u).sub (lo.mul v)

variable {K : Bounds} {k : ℝ}

include h hp tx hx b in
theorem price_spec {G S : Bounds} {g : ℝ} (tk : Bound K k) (tg : Bound G g)
    (hg : Density G) (ts : Bound S (β * sideSlope n x)) :
    Bound (price p K X B S G) (quote k β x g) := by
  rw [quote_rate n (tg.pos hg.1) (tx.pos hx.1)]
  have m := (tg.mul tx).mean (hg.mul hx tx.order)
  exact (((m.add ts).add (b.mul (patch_spec h hp tx hx tg hg))).sub tk).sub (tg.lg hg.1)

include h hp tx hx ty hy in
theorem net_spec (tk : Bound K k) :
    let g := 1+corr n
    Bound (net p K X Y) (g * (meanLoss (g*x) + meanLoss (g*y) - k - log g)) := by
  have hi := high_spec h
  have u := (hi.mul tx).mean (hp.high.mul hx tx.order)
  have v := (hi.mul ty).mean (hp.high.mul hy ty.order)
  exact hi.mul (((u.add v).sub tk).sub (hi.lg hp.high.1))

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
