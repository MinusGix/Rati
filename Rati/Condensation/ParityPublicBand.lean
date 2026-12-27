/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicBit
import Rati.Learning.DisclosureBand
import Rati.Learning.IntermediateBit

/-!
# The exact band of priors for the parity square

Both disagreement rows are the average of the two agreement
rows. At the actual prior, their rewards let the effective mass
move between those rows, subject to a cap of one half per row.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel

variable (n : Noise)

abbrev prior := (square n).p

/-- These weights already include the probability of agreement. -/
def band := Band.weights (1 / 2 - n.p) (1 / 2) (1 - n.p)

theorem band_nonneg (w) (h : w ∈ band n) : ∀ i, 0 ≤ w i :=
  Band.nonneg (by linarith only [n.small]) (by linarith only [n.small]) w h

theorem band_le {w} (h : w ∈ band n) (i) : w i ≤ 1 / 2 := by
  cases i
  · exact h.1.2
  linarith only [h.2,h.1.1]

theorem band_fit {a b : ℝ} (x : a ≤ 1 / 2) (y : b ≤ 1 / 2) (s : a + b ≤ 1 - n.p) :
    ∃ w ∈ band n, a ≤ w false ∧ b ≤ w true := by
  let t := max (1 / 2 - n.p) a
  refine ⟨fun i => if i then 1 - n.p - t else t,
    ⟨⟨le_max_left _ _,max_le (by linarith only [n.pos]) x⟩,show t + (1 - n.p - t) = _ by ring⟩,
    le_max_right _ _,?_⟩
  change b ≤ 1 - n.p - t
  rw [le_sub_comm]
  exact max_le (by linarith only [y]) (by linarith only [s])

abbrev effective := Intermediate.weights pick {(prior n).prob}

private theorem diff (u : Bool × Bool → Bool → ℝ) (i) :
    Intermediate.widths pick u i = u (i,i) i - u (i,i) (!i) +
      ((u (false,true) i - u (false,true) (!i)) +
       (u (true,false) i - u (true,false) (!i))) / 2 := by
  cases i <;> simp [Intermediate.widths,Intermediate.reduce,Intermediate.project,pick,
    Fintype.sum_prod_type] <;> ring

theorem effective_fit {v} (a : v ∈ effective n) : ∃ w ∈ band n, v ≤ w := by
  obtain ⟨⟨u,⟨w,g,b⟩,rfl⟩,_⟩ := a
  obtain rfl : w = (prior n).prob := g
  have d (x y i j) : u (x,y) i - u (x,y) j ≤ cell n x y :=
    (sub_le_self _ (b (x,y) j).1).trans (b (x,y) i).2
  have h (i) : Intermediate.widths pick u i ≤ 1 / 2 := by
    rw [diff]
    have l := d i i i (!i)
    have m := d false true i (!i)
    have r := d true false i (!i)
    simp only [cell,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false] at l m r
    linarith only [l,m,r]
  have t : Intermediate.widths pick u false + Intermediate.widths pick u true ≤ 1 - n.p := by
    have l := d false false false true
    have r := d true true true false
    simp only [cell,ite_true] at l r
    simp only [diff,Bool.not_false,Bool.not_true]
    linarith only [l,r]
  obtain ⟨w,g,x,y⟩ := band_fit n (h _) (h _) t
  exact ⟨w,g,by rintro (_|_) <;> [exact x; exact y]⟩

/-- Assign full rewards for correct agreement guesses and allocate
the two disagreement rewards according to the chosen prior. -/
def stakes (w : Bool → ℝ) (x : Bool × Bool) (i : Bool) :=
  if x.1 = x.2 then if x.1 = i then (1 - n.p) / 2 else 0
  else (w i - (1 / 2 - n.p)) / 2

theorem band_subset : band n ⊆ effective n := by
  intro w h
  refine ⟨⟨stakes n w,⟨_,mem_singleton _,?_⟩,?_⟩,band_nonneg n w h⟩
  · rintro ⟨x,y⟩ i
    have a := band_le n h false
    have b := band_le n h true
    change _ ∈ Icc _ (cell n x y)
    cases x <;> cases y <;> cases i <;>
      simp only [stakes,mem_Icc,cell,Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false] <;>
      constructor <;> linarith only [h.2,a,b,n.small]
  ext i
  rw [diff]
  cases i <;> simp [stakes] <;> linarith only [h.2]

theorem tests_band (A : Type) :
    tests (A := A) (effective n) = tests (band n) := by
  ext u
  constructor
  · rintro ⟨v,a,b⟩
    obtain ⟨w,h,l⟩ := effective_fit n a
    exact ⟨w,h,fun i j => ⟨(b i j).1,(b i j).2.trans (l i)⟩⟩
  rintro ⟨w,h,b⟩
  exact ⟨w,band_subset n h,b⟩

end Rati.Condensation.NoisyParity.Words.Public
