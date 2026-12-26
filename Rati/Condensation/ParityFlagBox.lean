/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagRational

/-!
# Checking a box with rational arithmetic

The noise interval carries endpoint bounds for the score and saving.
The same two tariffs and scaled credits certify all eight corners.
Only the bound on the tangent intercept needs a fresh logarithm.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
open Real Set Rati.Learning
open Rati.Condensation.Bracket

/-- Endpoint bounds for the pin and the saving over a constant. -/
structure Slice where
  p : ℚ
  q : ℚ
  θ : ℚ
  t : ℚ
  u : ℚ
  a : ℚ
  b : ℚ

structure Slice.Valid (s : Slice) (score : Noise → ℝ := Priority.pinScore) : Prop where
  left : s.p ∈ Ioo (0 : ℚ) 1
  right : s.q ∈ Ioo (0 : ℚ) 1
  cut : s.θ ∈ Ico (0 : ℚ) 1
  band : Band s.p s.q s.t s.u s.a s.b score

/-- One certificate contains a proposed silent mass, a multiplier
for the cap on announcements, and the two sets of prices. -/
structure Quote where
  M : ℚ
  μ : ℚ
  A : Rate
  B : Rate
  i : ℚ × ℚ
  j : ℚ × ℚ
  k : ℚ × ℚ
  l : ℚ × ℚ

def tag (x : ℚ) (c : ℚ × ℚ) : Mark := ⟨x,c.1,c.2⟩

def Quote.K (c : Quote) := 1 + (Fast.logs c.M).lo

def Quote.cash (c : Quote) (t a : ℚ) :=
  a + (c.K - c.M - c.μ * 0.31) - (c.A.price + c.B.price) * t

def box (s : Slice) (x y u v : ℚ) (c : Quote) : Bool :=
  let X := tag x c.i
  let X' := tag y c.j
  let Y := tag u c.k
  let Y' := tag v c.l
  let K := c.K - c.μ
  (decide (0 < c.M) && decide (0 ≤ c.μ) && c.A.ok s.θ && c.B.ok s.θ) &&
    (X.ok && X'.ok && Y.ok && Y'.ok) &&
    decide (K + (Fast.logs (2 * (1 - s.p))).hi ≤ c.A.base + c.B.base) &&
    plane s.p s.θ K c.A c.B X X' Y Y' (c.cash s.t s.a) &&
    plane s.q s.θ K c.A c.B X X' Y Y' (c.cash s.u s.b)

def Tile (s : Slice) (x y u v : ℚ) (score : Noise → ℝ := Priority.pinScore) : Prop :=
  Region s.p s.q s.θ x y u v score

variable {s : Slice} {x y u v : ℚ} {score : Noise → ℝ}

theorem box_sound (hs : s.Valid score) (c : Quote) (ok : box s x y u v c) :
    Tile s x y u v score := by
  simp only [box,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨pos,price⟩,l⟩,r⟩,⟨⟨⟨i,j⟩,k⟩,f⟩⟩,base⟩,low⟩,hi⟩ := ok
  have a : 0 ≤ c.A.price := of_decide_eq_true (Bool.and_eq_true_iff.mp l).1
  have b : 0 ≤ c.B.price := of_decide_eq_true (Bool.and_eq_true_iff.mp r).1
  have first := plane_sound hs.left hs.cut a b i j k f low
  have last := plane_sound hs.right hs.cut a b i j k f hi
  have den := mul_pos (show (0 : ℚ) < 2 by decide +kernel) (sub_pos.mpr hs.left.2)
  have rate := (add_le_add le_rfl (Fast.logs_spec den).2).trans
    (((Rat.cast_le (K := ℝ)).mpr base).trans' (Rat.cast_add _ _).symm.le)
  have tan : (c.K : ℝ) ≤ 1 + log c.M := by
    unfold Quote.K
    push_cast
    exact add_le_add le_rfl (Fast.logs_spec pos).1
  have left := Rat.cast_nonneg (K := ℝ) |>.mpr hs.left.1.le
  have right : (s.q : ℝ) < 1 := by exact_mod_cast hs.right.2
  have cut : (s.θ : ℝ) ≤ 1 := by exact_mod_cast hs.cut.2.le
  unfold Quote.cash at first last
  rw [Rat.cast_sub c.K c.μ] at first last
  push_cast at rate first last
  apply region_of_planes left right cut hs.band (Rate.valid hs.cut l) (Rate.valid hs.cut r)
    (K := c.K) (μ := c.μ) (X := (tag x c.i).real) (X' := (tag y c.j).real)
    (Y := (tag u c.k).real) (Y' := (tag v c.l).real) rate (Rat.cast_pos.mpr pos) tan
    (Rat.cast_nonneg.mpr price)
  · exact first
  exact last

/-- Construct a slice below the threshold using the entropy tangent
at q and a rational lower bound on its slope. -/
def lowSlice (p q θ d : ℚ) : Slice :=
  let u := (binary q).hi / 2
  let t := u + d * (p - q) / 2
  ⟨p,q,θ,t,u,(ln 2).lo - 3 * t,(ln 2).lo - 3 * u⟩

theorem lowSlice_of_le (bound : ∀ n, score n ≤ binEntropy n.p / 2) {p q θ d : ℚ}
    (hp : p ∈ Ioo (0 : ℚ) 1) (hq : q ∈ Ioo (0 : ℚ) 1) (ht : θ ∈ Ico (0 : ℚ) 1)
    (le : p ≤ q) (hd : d ≤ (ln (1 - q)).lo - (ln q).hi) :
    (lowSlice p q θ d).Valid score := by
  have slope := (Rat.cast_le (K := ℝ)).mpr hd
  have b := sub_le_sub (ln_spec (sub_pos.mpr hq.2)).1 (ln_spec hq.1).2
  have floor := (ln_spec (show (0 : ℚ) < 2 by decide +kernel)).1
  refine ⟨hp,hq,ht,?_⟩
  simp only [lowSlice]
  push_cast at slope b floor ⊢
  exact low_band_of_le bound (Rat.cast_pos.mpr hq.1) (by exact_mod_cast hq.2) (Rat.cast_le.mpr le)
    (by linarith only [(binary_spec hq).2]) (slope.trans b) floor

theorem lowSlice_valid {p q θ d : ℚ}
    (hp : p ∈ Ioo (0 : ℚ) 1) (hq : q ∈ Ioo (0 : ℚ) 1) (ht : θ ∈ Ico (0 : ℚ) 1)
    (le : p ≤ q) (hd : d ≤ (ln (1 - q)).lo - (ln q).hi) :
    (lowSlice p q θ d).Valid :=
  lowSlice_of_le (fun n => (pinScore_budget n).2) hp hq ht le hd

/-- Subdivision at explicit rational coordinates. On a square the
off-diagonal rectangle is needed only once, by reader exchange. -/
inductive Grid where
  | cell (c : Quote)
  | rows (m : ℚ) (left right : Grid)
  | cols (m : ℚ) (left right : Grid)
  | square (m : ℚ) (left middle right : Grid)

def Grid.check (s : Slice) (x y u v : ℚ) : Grid → Bool
  | .cell c => box s x y u v c
  | .rows m l r => l.check s x m u v && r.check s m y u v
  | .cols m l r => l.check s x y u m && r.check s x y m v
  | .square m l c r =>
    (decide (x = u) && decide (y = v)) && l.check s x m x m &&
      c.check s m y x m && r.check s m y m y

theorem Grid.sound (hs : s.Valid score) (g : Grid) (ok : g.check s x y u v) :
    Tile s x y u v score := by
  induction g generalizing x y u v with
  | cell c => exact box_sound hs c ok
  | rows m l r a b =>
    simp only [check,Bool.and_eq_true] at ok
    exact Region.join_left (a ok.1) (b ok.2)
  | cols m l r a b =>
    simp only [check,Bool.and_eq_true] at ok
    exact Region.join_right (a ok.1) (b ok.2)
  | square m l c r a b d =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,rfl⟩,i⟩,j⟩,k⟩ := ok
    exact Region.join_square (a i) (b j) (d k)

theorem Grid.full (hs : s.Valid) (g : Grid) (ok : g.check s 0 (1 / 2) 0 (1 / 2)) :
    Region s.p s.q s.θ 0 (1 / 2) 0 (1 / 2) := by
  simpa [Tile] using Grid.sound hs g ok

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
