/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagReserveRange

/-!
# A rational test for contact throughout a box

The oriented comparison uses a small positive allowance above the
largest possible difference of the two tolls. Every test below is on
rational numbers. The widths and all unknown mask probabilities in the
conclusion are real.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

open Contact

def allowance (D : Bounds) := max 0 D.hi + 1 / 10^9

private theorem allowance_gt {D : Bounds} {d : ℝ} (h : Bound D d) : d < allowance D := by
  apply h.2.trans_lt
  apply Rat.cast_lt.mpr
  exact lt_add_of_le_of_pos (le_max_right _ _) (by decide +kernel)

private theorem allowance_pos (D : Bounds) : 0 < (allowance D : ℝ) :=
  Rat.cast_pos.mpr (add_pos_of_nonneg_of_pos (le_max_left _ _) (by decide +kernel))

def tests (p U X Y A B : Bounds) (θ c ζ ν : ℚ) : Bool :=
  let a := low p
  let b := high p
  let K := tangent p X Y
  let H := b*point (allowance (spread p U X Y A B))
  let F := high p * costPer p X Y A B
  let S := col p X Y A
  let T := row p U Y A
  (decide (0 < A.lo) && decide (0 < B.lo)) &&
    (decide ((3*H).hi ≤ F.lo) && decide ((2*H).hi ≤ (A*b).lo) &&
      decide ((2*H).hi ≤ (B*b).lo)) &&
    clear p A (price p K X B S a) (price p K X B S b) (bill p Y) θ c &&
    clear p B (price p K Y A T a) (price p K Y A T b) (bill p X) θ c &&
    decide ((K+lg b+X*Y*point ν).hi < base A (b*Y) θ + base B (b*X) θ) &&
    (decide ((2*H).hi < (net p K X Y).lo) &&
      decide ((2*H).hi < (changeCost p U X Y A B).lo) &&
      decide ((F+2*H).hi < (fee p X Y c ζ ν).lo))

def setup (p U X Y : Bounds) (θ c ζ ν : ℚ) : Bool :=
  let b := high p
  (decide (1 / 2 ≤ θ) && decide (θ ≤ 1-p.hi) &&
    decide (1 / 2 ≤ c) && decide (c < 1)) &&
  (decide (0 < ζ) && decide (0 ≤ ν)) &&
  (decide ((b*X).hi < 1-c) && decide ((b*Y).hi < 1-c) &&
    decide ((b*X).hi < 1-θ) && decide ((b*Y).hi < 1-θ)) &&
  (decide (0 < (silent p X Y).lo) && decide (0 < (rightSlope p U Y).lo) &&
    decide (0 < (slope p X).lo))

def contact (p U X Y : Bounds) (θ c ζ ν : ℚ) : Bool :=
  let A := first p U Y
  setup p U X Y θ c ζ ν && tests p U X Y A (second p X Y A) θ c ζ ν

variable {p U X Y A B : Bounds} {θ c ζ ν : ℚ} {n : Noise} {x y α β : ℝ}

def Supported (n : Noise) (θ c x y : ℝ) :=
  ∃ α β ζ ν H, Stationary n x y α β ∧ Pass n.p θ c x y α β ζ ν H

private theorem tests_ok (h : Bound p n.p) (hp : Half p)
    (tx : Bound X x) (hx : Thin X) (ty : Bound Y y) (hy : Thin Y)
    (tu : Bound U (pinMass n)) (hu : Thin U)
    (a : Bound A α) (b : Bound B β) (stat : Stationary n x y α β)
    (ready : setup p U X Y θ c ζ ν) (ok : tests p U X Y A B θ c ζ ν) :
    Supported n θ c x y := by
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq] at ready
  obtain ⟨⟨⟨⟨⟨⟨cut,top⟩,cap⟩,endc⟩,⟨z,v⟩⟩,⟨⟨⟨xc,yc⟩,xt⟩,yt⟩⟩,⟨⟨m,_⟩,_⟩⟩ := ready
  simp only [tests,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨l,r⟩,⟨⟨tr,ra⟩,rb⟩⟩,u⟩,w⟩,e⟩,⟨⟨s,o⟩,f⟩⟩ := ok
  have ht : θ ∈ Ioo (0:ℚ) 1 :=
    ⟨by linarith only [cut],by linarith only [top,hp.1,h.order]⟩
  have hc : c ∈ Ioo (0:ℚ) 1 := ⟨by linarith only [cap],endc⟩
  have ca : (1:ℝ)/2 ≤ c := by simpa using (Rat.cast_le (K := ℝ)).mpr cap
  have ct : (1:ℝ)/2 ≤ θ := by simpa using (Rat.cast_le (K := ℝ)).mpr cut
  have up : (θ:ℝ) ≤ 1-p.hi := by simpa using (Rat.cast_le (K := ℝ)).mpr top
  have hi := high_spec h
  have lo := low_spec h
  have Xc : (1+corr n)*x < 1-c := by
    apply (hi.mul tx).2.trans_lt
    simpa using (Rat.cast_lt (K := ℝ)).mpr xc
  have Yc : (1+corr n)*y < 1-c := by
    apply (hi.mul ty).2.trans_lt
    simpa using (Rat.cast_lt (K := ℝ)).mpr yc
  have bp := add_pos zero_lt_one (corr_pos n)
  have ap := a.pos l
  have bq := b.pos r
  have K := one.add ((silent_spec h hp tx hx ty hy).lg m)
  have D := spread_spec h hp tx hx ty hy tu hu a b
  have H := hi.mul (exact_point (allowance (spread p U X Y A B)))
  have F := costPer_spec h hp tx hx ty hy a b stat
  have S := col_spec h hp tx hx ty hy a
  have T := row_spec h hp ty hy tu hu a
  rw [← column_rate stat] at S
  rw [← row_rate stat] at T
  refine ⟨α,β,ζ,ν,_,stat,⟨⟨ct,up.trans (sub_le_sub_left h.2 _)⟩,
    ⟨ca,by exact_mod_cast endc.le⟩,?_,?_,ap,bq,Rat.cast_pos.mpr z,Rat.cast_nonneg.mpr v,
    (mul_pos bp (allowance_pos (spread p U X Y A B))).le,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rwa [← high_eq]
  · rwa [← high_eq]
  · rw [← high_eq]
    have i := mul_lt_mul_of_pos_left (allowance_gt D) bp
    linarith only [i,difference_eq stat (tx.pos hx.1) (ty.pos hy.1)]
  · rw [← high_eq]
    exact (three.mul H).le F tr
  · rw [← high_eq]
    exact (two.mul H).le (a.mul hi) ra
  · rw [← high_eq]
    exact (two.mul H).le (b.mul hi) rb
  · have g := bill_spec h hp ty hy
    rw [markCost,high_eq] at g
    dsimp only
    rw [← high_eq,← low_eq]
    exact clear_ok h hp a ap.le (price_spec h hp tx hx b K lo hp.low S)
      (price_spec h hp tx hx b K hi hp.high S) g ht hc u
  · have g := bill_spec h hp tx hx
    rw [markCost,high_eq] at g
    dsimp only
    rw [← high_eq,← low_eq]
    exact clear_ok h hp b bq.le (price_spec h hp ty hy a K lo hp.low T)
      (price_spec h hp ty hy a K hi hp.high T) g ht hc w
  · rw [← high_eq]
    have k := (K.add (hi.lg hp.high.1)).add ((tx.mul ty).mul (exact_point ν))
    have m := k.2.trans_lt ((Rat.cast_lt (K := ℝ)).mpr e)
    rw [Rat.cast_add] at m
    exact m.trans_le (add_le_add (base_lower (hi.mul ty) (hp.high.mul hy ty.order) a l.le ht cut yt)
      (base_lower (hi.mul tx) (hp.high.mul hx tx.order) b r.le ht cut xt))
  · dsimp only
    rw [← high_eq]
    exact ((two.mul H).lt (net_spec h hp tx hx ty hy K) s).trans_le
      (combined_lower bp (ty.pos hy.1) (by linarith only [Yc,ca]) ap.le)
  · dsimp only
    rw [← high_eq,← low_eq]
    have d := ((two.mul H).lt (changeCost_spec h hp tx hx ty hy tu hu a b) o).trans_le
      (contrast_le stat ap.le (hx.real tx) (hy.real ty))
    linarith only [d]
  dsimp only
  rw [← high_eq]
  exact (F.add (two.mul H)).lt (fee_spec h hp tx hx ty hy) f

theorem contact_ok (h : Bound p n.p) (hp : Half p)
    (tx : Bound X x) (hx : Thin X) (ty : Bound Y y) (hy : Thin Y)
    (tu : Bound U (pinMass n)) (hu : Thin U) (ok : contact p U X Y θ c ζ ν) :
    Supported n θ c x y := by
  obtain ⟨ready,test⟩ := Bool.and_eq_true_iff.mp ok
  have e : setup p U X Y θ c ζ ν := ready
  simp only [setup,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨α,β,stat,a,b⟩ := stationary h hp tx hx ty hy tu hu e.2.1.2 e.2.2
  exact tests_ok h hp tx hx ty hy tu hu a b stat ready test

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
