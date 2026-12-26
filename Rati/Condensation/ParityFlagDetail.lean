/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagIncomeCheck
import Rati.Condensation.ParityFlagMosaic

/-!
# Checking a rectangle with the same rebate in both orders

Four additional rational parameters suffice beyond the ordinary bid.
The cap c sets the charge condition, ζ and ν set the reserve, and
τ is the uniform rebate on a charged agreement.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
open Real Set Rati.Learning

/-- Prices and reserve witnesses for one rectangle. -/
structure Detail where
  bid : Quote
  c : ℚ
  ζ : ℚ
  ν : ℚ
  τ : ℚ

namespace Detail

def density (d : Detail) := d.c*d.c/(2*d.ζ^2)

def fund (d : Detail) : Fund := ⟨d.bid.M,d.bid.K,d.bid.μ,d.ζ,d.density,d.ν⟩

def available (d : Detail) (p x y : ℚ) :=
  let r := d.density
  2*d.ζ*r - 0.6932*(2*(1-p)) - r*(1-d.bid.M) -
    d.ν*(x+y-(1-d.bid.M)) - x*y*(r-d.ν)^2/2

def finance (d : Detail) (p x y : ℚ) :=
  let a := d.bid
  decide (0 < a.M ∧ a.M ≤ 1 ∧ 0 ≤ a.μ ∧ 0 < d.ζ ∧ 0 ≤ d.ν ∧ 0 ≤ d.τ ∧
    d.τ ≤ d.available p x y ∧
    a.K-a.μ+(Fast.logs (2*(1-p))).hi+x*y*d.ν ≤ a.A.base+a.B.base)

variable {d : Detail} {p x y : ℚ}

theorem valid (ok : d.finance p x y) :
    d.fund.Valid p d.c 0.31 x y (d.bid.K - (d.bid.μ:ℝ))
      (d.bid.K - (d.bid.M:ℝ) - d.bid.μ*0.31) d.τ ((x:ℝ)*y*d.ν) := by
  simp only [finance,decide_eq_true_eq] at ok
  obtain ⟨m,u,a,z,v,_,f,_⟩ := ok
  have h := (Fast.logs_spec m).1
  replace f := (Rat.cast_le (K := ℝ)).mpr f
  unfold available at f
  push_cast at f
  refine ⟨by norm_num,⟨Rat.cast_pos.mpr m,by simpa [fund] using (Rat.cast_le (K := ℝ)).mpr u⟩,
    ?_,Rat.cast_nonneg.mpr a,le_rfl,le_rfl,Rat.cast_pos.mpr z,?_,Rat.cast_nonneg.mpr v,
    le_rfl,f⟩
  · simp only [fund,Quote.K,Rat.cast_add,Rat.cast_one]
    exact add_le_add le_rfl h
  simp only [fund,density]
  push_cast
  rfl

theorem rate (hp : p < 1) (ok : d.finance p x y) :
    d.bid.K - (d.bid.μ:ℝ) + log (2*(1-(p:ℝ))) + x*y*(d.ν:ℝ) ≤
      d.bid.A.real.base + d.bid.B.real.base := by
  simp only [finance,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,_,e⟩ := ok
  have g := (Fast.logs_spec (mul_pos (by decide +kernel : (0:ℚ) < 2) (sub_pos.mpr hp))).2
  replace e := (Rat.cast_le (K := ℝ)).mpr e
  push_cast at g e ⊢
  exact (add_le_add (add_le_add le_rfl g) le_rfl).trans e

theorem positive (ok : d.finance p x y) : (0:ℝ) ≤ d.τ := by
  simp only [finance,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,e,_⟩ := ok
  exact Rat.cast_nonneg.mpr e

end Detail

def detail : Rule Detail := fun s x y u v d =>
  let a := d.bid
  let X := tag x a.i
  let X' := tag y a.j
  let Y := tag u a.k
  let Y' := tag v a.l
  let K := a.K-a.μ
  decide (0 < s.θ ∧ s.θ ≤ d.c ∧ 1/2 ≤ d.c ∧ d.c < 1 ∧ s.p < 1-d.c ∧ s.q < 1-d.c) &&
  (a.A.ok s.θ && a.B.ok s.θ && d.finance s.p y v) &&
  (marked X && marked X' && marked Y && marked Y') &&
  face s.p s.θ d.c K d.τ a.A a.B X X' Y Y' (a.cash s.t s.a) &&
  face s.q s.θ d.c K d.τ a.A a.B X X' Y Y' (a.cash s.u s.b)

theorem detail_sound : Sound detail := by
  intro s x y u v d hs ok
  simp only [detail,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨t,e,c,f,p,q⟩,⟨⟨l,r⟩,cash⟩⟩,⟨⟨⟨i,j⟩,k⟩,m⟩⟩,low⟩,hi⟩ := ok
  have a : 0 ≤ d.bid.A.price := of_decide_eq_true (Bool.and_eq_true_iff.mp l).1
  have b : 0 ≤ d.bid.B.price := of_decide_eq_true (Bool.and_eq_true_iff.mp r).1
  have ht : s.θ ∈ Ioo (0:ℚ) 1 := ⟨t,hs.cut.2⟩
  have hc : d.c ∈ Ioo (0:ℚ) 1 := ⟨t.trans_le e,f⟩
  have first := face_ok hs.left ht hc p a b i j k m low
  have last := face_ok hs.right ht hc q a b i j k m hi
  have left := Rat.cast_nonneg (K := ℝ) |>.mpr hs.left.1.le
  have right : (s.q:ℝ) ≤ 1-d.c := by simpa using (Rat.cast_le (K := ℝ)).mpr q.le
  have cap : (d.c:ℝ) ∈ Icc (1/2:ℝ) 1 :=
    ⟨by simpa using (Rat.cast_le (K := ℝ)).mpr c,by exact_mod_cast f.le⟩
  unfold Quote.cash at first last
  push_cast at first last
  exact solvedBox_of_faces left right (Rat.cast_le.mpr e) cap hs.band
    (Rate.valid hs.cut l) (Rate.valid hs.cut r) (Detail.positive cash)
    (Detail.rate hs.left.2 cash) (Detail.valid cash) first last

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
