/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiseRange
import Rati.Condensation.ParityRisePayment
import Rati.Condensation.ParityFlagBox

/-!
# Rational verification of prices for agreements

Check the eight corners of a rectangular box. The existing interpolation
lemmas carry separate prices for agreements an unmarked row can buy.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Rise
open Real Set Weak Weak.FlagBound Weak.FlagBound.Check Rati.Learning

/-- One ordinary bid and three prices for conditional surprise. -/
structure Terms where
  bid : Quote
  g : ℚ
  a : ℚ
  b : ℚ

private def entropyFloor (z : ℚ) := if z = 1 then 0 else (Fast.binaryLog z).lo

def Terms.rates (d : Terms) (z : ℚ) : Bool :=
  decide (z ∈ Ioc (0 : ℚ) 1) && decide (0 ≤ d.g) &&
    decide (d.a ≤ d.g * -(Fast.logs 0.545).hi) &&
    decide ((1-z)*d.a + z*d.b ≤ d.g * -(Fast.logs 0.545).hi) &&
    decide (z*d.b ≤ d.g * entropyFloor z)

theorem Terms.rates_sound {z : ℚ} {d : Terms} (ok : d.rates z) :
    Rates 0.545 z d.g d.a d.b := by
  simp only [rates,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hz,g⟩,x⟩,y⟩,a⟩ := ok
  have hg := (Rat.cast_nonneg (K := ℝ)).mpr g
  have lt : (entropyFloor z : ℝ) ≤ binEntropy z := by
    rcases hz.2.eq_or_lt with e|l
    · simp [entropyFloor,e]
    rw [entropyFloor,ite_eq_right l.ne]
    exact (Fast.bit_spec ⟨hz.1,l⟩).1
  have h := mul_le_mul_of_nonneg_left (neg_le_neg (Fast.logs_spec
    (show (0 : ℚ) < 0.545 by decide +kernel)).2) hg
  have i := ((Rat.cast_le (K := ℝ)).mpr x)
  have j := ((Rat.cast_le (K := ℝ)).mpr y)
  have k := ((Rat.cast_le (K := ℝ)).mpr a)
  push_cast at i j k h
  exact ⟨⟨Rat.cast_nonneg.mpr hz.1.le,by exact_mod_cast hz.2⟩,hg,i.trans h,j.trans h,
    k.trans (mul_le_mul_of_nonneg_left lt hg)⟩

def boxCheck (x y u v : ℚ) (d : Terms) : Bool :=
  let c := d.bid
  let X := tag x c.i
  let X' := tag y c.j
  let Y := tag u c.k
  let Y' := tag v c.l
  let K := c.K - c.μ
  let w := c.cash 0.22 0.0331 - d.g * 0.08
  (decide (0 < c.M) && decide (0 ≤ c.μ) && c.A.ok 0.545 && c.B.ok 0.545) &&
    (X.ok && X'.ok && Y.ok && Y'.ok) && d.rates (2*v) &&
    decide (K + (Fast.logs (2*0.16011)).hi ≤ c.A.base + c.B.base) &&
    decide (K + (Fast.logs (2*(1-0.15895))).hi ≤ c.A.base + c.B.base + d.a) &&
    plane 0.15895 0.545 K c.A c.B X X' Y Y' w (K-d.b) &&
    plane 0.16011 0.545 K c.A c.B X X' Y Y' w (K-d.b)

/-- Property of a rectangle of row and column widths. The price is
uniform for the entire noise interval. -/
def Box (x y u v : ℚ) : Prop :=
  ∀ {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J) (f : I × J → ℝ),
    Window n → width E 0.545 ∈ Icc (x : ℝ) y → width E.swap 0.545 ∈ Icc (u : ℝ) v →
    E.mass ≤ 0.31 → Pays E f →
    E.singleton ≤ 0.22 → E.swap.singleton ≤ 0.22 → Cells.contribution E.retained ≤ 0.22 →
    0.08 < E.P.expect (fun w => agree E w * f w)

variable {x y u v : ℚ}

private theorem log_base {K x a : ℚ} (h : K + (Fast.logs x).hi ≤ a) (pos : 0 < x) :
    (K : ℝ) + log x ≤ a := by
  have e := (Rat.cast_le (K := ℝ)).mpr h
  rw [Rat.cast_add] at e
  exact (add_le_add le_rfl (Fast.logs_spec pos).2).trans e

theorem box_sound (d : Terms) (ok : boxCheck x y u v d) : Box x y u v := by
  simp only [boxCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,price⟩,l⟩,r⟩,⟨⟨⟨i,j⟩,k⟩,f⟩⟩,rates⟩,off⟩,on⟩,low⟩,high⟩ := ok
  have hl : (0.15895 : ℚ) ∈ Ioo 0 1 := by decide +kernel
  have hr : (0.16011 : ℚ) ∈ Ioo 0 1 := by decide +kernel
  have ht : (0.545 : ℚ) ∈ Ico 0 1 := by decide +kernel
  have a := Rate.valid ht l
  have b := Rate.valid ht r
  have c : 0 ≤ d.bid.A.price := of_decide_eq_true (Bool.and_eq_true_iff.mp l).1
  have e : 0 ≤ d.bid.B.price := of_decide_eq_true (Bool.and_eq_true_iff.mp r).1
  have first := plane_sound hl ht c e i j k f low
  have last := plane_sound hr ht c e i j k f high
  have left := log_base off (by decide +kernel)
  have right := log_base on (by decide +kernel)
  have rt := Terms.rates_sound rates
  have tan : (d.bid.K : ℝ) ≤ 1 + log d.bid.M := by
    unfold Quote.K
    push_cast
    exact add_le_add le_rfl (Fast.logs_spec pos).1
  unfold Quote.cash at first last
  rw [Rat.cast_sub d.bid.K d.bid.μ] at first last
  push_cast at left right first last a b rt
  intro n I J _ _ E F hn hx hy small paid l' r' joint
  obtain ⟨s,t,mix,en⟩ := mix_exists hn
  have full := Plane.noise mix (by norm_num) (by norm_num) a.1 b.1 (by norm_num) first last
  rw [← en,mix.same] at full
  obtain ⟨X,Y,hX,hY,h⟩ := full.fill a.1 b.1 (by norm_num) hx hy
  have p : 2 * Y.mass ≤ 2 * (v : ℝ) := by rw [hY]; gcongr; exact hy.2
  refine charge_lower E (t := 0.22) ⟨by linarith [hn.2],by linarith [hn.2]⟩ a b ?_ ?_
    hX hY (silent_bound small (by norm_num) (Rat.cast_pos.mpr pos) tan (Rat.cast_nonneg.mpr price))
    ?_ h rt p paid l' r' joint
  · exact (add_le_add le_rfl (log_le_log (mul_pos (by norm_num) n.pos)
      (by linarith only [hn.2]))).trans left
  · exact (add_le_add le_rfl (log_le_log (by linarith only [n.small])
      (by linarith only [hn.1]))).trans right
  simp only [Rate.real]
  linarith only [hn.room]

/-- Each rectangle can have its own prices. -/
inductive CoverTree where
  | cell (d : Terms)
  | rows (m : ℚ) (l r : CoverTree)
  | cols (m : ℚ) (l r : CoverTree)

namespace CoverTree

def check (x y u v : ℚ) : CoverTree → Bool
  | .cell d => boxCheck x y u v d
  | .rows m l r => l.check x m u v && r.check m y u v
  | .cols m l r => l.check x y u m && r.check x y m v

theorem sound (t : CoverTree) (ok : t.check x y u v) : Box x y u v := by
  induction t generalizing x y u v with
  | cell d => exact box_sound d ok
  | rows m _ _ left right =>
    simp only [check,Bool.and_eq_true] at ok
    intro n I J _ _ E F h hx hy
    rcases le_total (width E 0.545) (m : ℝ) with l|r
    · exact left ok.1 E F h ⟨hx.1,l⟩ hy
    exact right ok.2 E F h ⟨r,hx.2⟩ hy
  | cols m _ _ left right =>
    simp only [check,Bool.and_eq_true] at ok
    intro n I J _ _ E F h hx hy
    rcases le_total (width E.swap 0.545) (m : ℝ) with l|r
    · exact left ok.1 E F h hx ⟨hy.1,l⟩
    exact right ok.2 E F h hx ⟨r,hy.2⟩

variable {m : ℚ} {l r : CoverTree}

theorem checkRows (a : l.check x m u v) (b : r.check m y u v) :
    (rows m l r).check x y u v := Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem checkCols (a : l.check x y u m) (b : r.check x y m v) :
    (cols m l r).check x y u v := Bool.and_eq_true_iff.mpr ⟨a,b⟩

end CoverTree

end Rati.Condensation.NoisyParity.Masks.Rise
