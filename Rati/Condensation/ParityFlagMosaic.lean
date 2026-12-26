/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSolved

/-!
# Checking a subdivision with contact and separation

Each leaf proves the same assertion about real tables. The checker
also accepts a further type of leaf together with its soundness proof.
A square needs the off-diagonal child in just one orientation.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
open Real Set Rati.Learning

open Rati.Condensation.Bracket
open FlagBound.Interval

variable {s : Slice} {u v x y z w θ c ζ ν : ℚ}

def noise (s : Slice) : Bounds := ⟨s.p,s.q⟩

def Fits (s : Slice) (x y z w : ℚ) := SolvedBox s.p s.q s.θ x y z w

def touch (s : Slice) (u v x y z w c ζ ν : ℚ) :=
  let p := noise s
  let X : Bounds := ⟨x,y⟩
  let Y : Bounds := ⟨z,w⟩
  let U : Bounds := ⟨u,v⟩
  decide (0 < x ∧ y ≤ 1/4 ∧ 0 < z ∧ w ≤ 1/4) &&
    contact p U X Y s.θ c ζ ν && contact p U Y X s.θ c ζ ν

theorem touch_ok (pin : PinnedWidth s.p s.q u v) (ok : touch s u v x y z w c ζ ν) :
    Fits s x y z w := by
  simp only [touch,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨a,b,d,e⟩,l⟩,r⟩ := ok
  have hx : Thin ⟨x,y⟩ := ⟨a,b⟩
  have hy : Thin ⟨z,w⟩ := ⟨d,e⟩
  intro n hn i hi j hj
  have h : Bound (noise s) n.p := hn
  have tx : Bound ⟨x,y⟩ i := hi
  have ty : Bound ⟨z,w⟩ j := hj
  exact solved_of_contact (hx.real tx) (hy.real ty)
    (contact_ok h pin.domain tx hx ty hy (pin.pin n h) pin.size l)
    (contact_ok h pin.domain ty hy tx hx (pin.pin n h) pin.size r)

inductive Mosaic (C : Type) where
  | far (c : Quote)
  | near (c ζ ν : ℚ)
  | extra (a : C)
  | rows (m : ℚ) (left right : Mosaic C)
  | cols (m : ℚ) (left right : Mosaic C)
  | square (m : ℚ) (left middle right : Mosaic C)

abbrev Rule (C : Type) := Slice → ℚ → ℚ → ℚ → ℚ → C → Bool

variable {C : Type} {test : Rule C}

def Sound (test : Rule C) :=
  ∀ {s : Slice} {x y z w : ℚ} {a : C}, s.Valid → test s x y z w a → Fits s x y z w

def Mosaic.check (test : Rule C) (s : Slice) (u v x y z w : ℚ) : Mosaic C → Bool
  | .far a => box s x y z w a
  | .near c ζ ν => touch s u v x y z w c ζ ν
  | .extra a => test s x y z w a
  | .rows m l r => l.check test s u v x m z w && r.check test s u v m y z w
  | .cols m l r => l.check test s u v x y z m && r.check test s u v x y m w
  | .square m l a r =>
    (decide (x = z) && decide (y = w)) && l.check test s u v x m x m &&
      a.check test s u v m y x m && r.check test s u v m y m y

/-- Split the kernel computations for a large subdivision into bounded
pieces. Each application follows one constructor of the certificate. -/
theorem Mosaic.checkRows {m : ℚ} {l r : Mosaic C}
    (a : l.check test s u v x m z w) (b : r.check test s u v m y z w) :
    (rows m l r).check test s u v x y z w := by
  simp only [check,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem Mosaic.checkCols {m : ℚ} {l r : Mosaic C}
    (a : l.check test s u v x y z m) (b : r.check test s u v x y m w) :
    (cols m l r).check test s u v x y z w := by
  simp only [check,Bool.and_eq_true]
  exact ⟨a,b⟩

theorem Mosaic.checkSquare {m : ℚ} {l d r : Mosaic C}
    (a : l.check test s u v x m x m) (b : d.check test s u v m y x m)
    (c : r.check test s u v m y m y) :
    (square m l d r).check test s u v x y x y := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨trivial,trivial⟩,a⟩,b⟩,c⟩

theorem Mosaic.sound (spec : Sound test) (hs : s.Valid) (pin : PinnedWidth s.p s.q u v)
    (g : Mosaic C) (ok : g.check test s u v x y z w) : Fits s x y z w := by
  induction g generalizing x y z w with
  | far c =>
    exact Region.cover (box_sound hs c ok)
  | near c ζ ν => exact touch_ok pin ok
  | extra a => exact spec hs ok
  | rows m l r a b =>
    simp only [check,Bool.and_eq_true] at ok
    exact SolvedBox.join_left (a ok.1) (b ok.2)
  | cols m l r a b =>
    simp only [check,Bool.and_eq_true] at ok
    exact SolvedBox.join_right (a ok.1) (b ok.2)
  | square m l c r a b d =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨rfl,rfl⟩,i⟩,j⟩,k⟩ := ok
    exact SolvedBox.join_square (a i) (b j) (d k)

def noExtra : Rule Empty := fun _ _ _ _ _ e => nomatch e

theorem noExtra_sound : Sound noExtra := by
  intro s x y z w a
  exact nomatch a

/-- The conclusion of each complete subdivision, with the marking
threshold and all certificate data hidden. -/
def Window (p q : ℝ) := ∀ n : Noise, n.p ∈ Icc p q → FlagsOnFour n

theorem Window.join {p q r : ℝ} (l : Window p q) (u : Window q r) : Window p r := by
  intro n hn
  rcases le_total n.p q with h|h
  · exact l n ⟨hn.1,h⟩
  exact u n ⟨h,hn.2⟩

instance : Trans Window Window Window := ⟨Window.join⟩

def boundsOK (s : Slice) (x y u v : ℚ) :=
  decide (s.q ≤ 0.30 ∧ 1 / 2 ≤ s.θ ∧ s.θ ≤ 1-s.q) &&
    trial s.p s.q x y u v s.t s.u

theorem Mosaic.window (spec : Sound test) (hs : s.Valid) (hb : boundsOK s x y u v)
    (g : Mosaic C) (ok : g.check test s u v 0 (1 / 2) 0 (1 / 2)) : Window s.p s.q := by
  simp only [boundsOK,Bool.and_eq_true,decide_eq_true_eq] at hb
  obtain ⟨⟨e,f,h⟩,t⟩ := hb
  have box := g.sound spec hs (trial_ok hs.band t) ok
  have le : (s.q:ℝ) ≤ 0.30 := by simpa using (Rat.cast_le (K := ℝ)).mpr e
  have low : (1:ℝ)/2 ≤ s.θ := by simpa using (Rat.cast_le (K := ℝ)).mpr f
  have hi : (s.θ:ℝ) ≤ 1-s.q := by simpa using (Rat.cast_le (K := ℝ)).mpr h
  intro n hn I J _ _ X Y
  have full : SolvedBox s.p s.q s.θ 0 (1/2) 0 (1/2) := by simpa [Fits] using box
  exact full.flags (n := n) hn (hn.2.trans le) ⟨low,hi.trans (sub_le_sub_left hn.2 1)⟩ X Y

/-- A trial at the upper endpoint also supplies the lower score for the
width test, so only two pairs of proposed biases are needed. -/
def moving (s : Slice) (m : Move) (u v : ℚ) :=
  decide (0 < s.p ∧ s.p < 1 ∧ 0 < s.q ∧ s.q < 1 ∧ 0 ≤ s.θ ∧ s.θ < 1) &&
    m.test s.p s.q s.t s.u s.a s.b && boundsOK s m.u m.v u v

theorem Mosaic.moving (spec : Sound test) (m : Move) (hs : moving s m u v)
    (g : Mosaic C) (ok : g.check test s u v 0 (1 / 2) 0 (1 / 2)) : Window s.p s.q := by
  simp only [Check.moving,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨a,b,d,e,f,h⟩,move⟩,bounds⟩ := hs
  exact g.window spec ⟨⟨a,b⟩,⟨d,e⟩,⟨f,h⟩,Move.sound move⟩ bounds ok

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
