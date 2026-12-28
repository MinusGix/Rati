/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchSquare
import Rati.Condensation.ParityNewtonMessage

/-!
# Reuse the three crossing residuals at fixed noise

For gate price `a`, earlier singleton `B`, later singleton `A` and joint
price `J`, the Newton right hand side is
`(2(a-B), 2(a-A), 2(J-a)+2(a-B)+2(a-A))`. Deducting its first two
entries from the last gives a direct comparison with the gate.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

open Refinement

/-- Twice the excess of the joint price over the gate. -/
def surplus (v : Point ℚ) := v.r - v.p - v.q

/-- The two measured discrepancies. These are all a step needs. -/
def testFirst (v : Point ℚ) := (-v.p - min 0 (surplus v)) / 2
def testOther (v : Point ℚ) := (-v.q - min 0 (surplus v)) / 2

/-- Prices rounded using the same logarithms as the crossing search. -/
structure Prices where
  gate : ℚ
  first : ℚ
  other : ℚ
  joint : ℚ

def Prices.cap (c : Prices) := min c.gate c.joint

def prices (b : ℕ) (p x y : ℚ) : Prices :=
  let a := binaryBits b p / 2
  let v := rhs b ⟨p,x,y⟩
  ⟨a, a - v.p/2, a - v.q/2, a + surplus v / 2⟩

theorem tests_eq (b : ℕ) (p x y : ℚ) :
    let c := prices b p x y
    let v := rhs b ⟨p,x,y⟩
    testFirst v = c.first - c.cap ∧ testOther v = c.other - c.cap := by
  let v := rhs b ⟨p,x,y⟩
  simp only [testFirst, testOther, Prices.cap, prices]
  rcases le_total 0 (surplus v) with h | h
  · rw [min_eq_left h,min_eq_left (le_add_of_nonneg_right (div_nonneg h zero_le_two))]
    constructor <;> ring
  rw [min_eq_right h,min_eq_right (add_le_of_nonpos_right
    (div_nonpos_of_nonpos_of_nonneg h zero_le_two))]
  constructor <;> ring

def single (b : ℕ) (p x y : ℚ) :=
  (binaryBits b (p*y) + (1-x)*binaryBits b ((1-p)*y)) / 2

theorem prices_eq (b : ℕ) (p x y : ℚ) :
    prices b p x y =
      ⟨binaryBits b p / 2, single b p 0 x, single b p x y,
       logBits b 2 - binaryBits b p + single b p x y + single b p 0 x -
         messageBits b ⟨p,x,y⟩⟩ := by
  simp only [prices,rhs,surplus,single,messageBits,Prices.mk.injEq]
  exact ⟨trivial,by ring,by ring,by ring⟩

variable {p x y : ℚ}

theorem single_error (b : ℕ) (hp : p ∈ Icc (0 : ℚ) 1) (hx : x ∈ Icc (0 : ℚ) 1)
    (hy : y ∈ Icc (0 : ℚ) 1) :
    |(single b p x y : ℝ) - left p x y| ≤ unitError b := by
  have mult {u : ℚ} (h : u ∈ Icc (0 : ℚ) 1) : u*y ∈ Icc (0 : ℚ) 1 :=
    ⟨mul_nonneg h.1 hy.1, (mul_le_of_le_one_left hy.1 h.2).trans hy.2⟩
  have a := binaryBits_error b (mult hp)
  have c := binaryBits_error b (mult (u := 1-p)
    ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩)
  have g : (1:ℝ) - x ∈ Icc 0 1 := by
    exact ⟨sub_nonneg.mpr (by simpa using (Rat.cast_le (K := ℝ)).mpr hx.2),
      sub_le_self _ (Rat.cast_nonneg.mpr hx.1)⟩
  have h := (mul_le_mul_of_nonneg_left c g.1).trans (mul_le_of_le_one_left (unitError_pos b).le g.2)
  rw [← abs_of_nonneg g.1, ← abs_mul] at h
  rw [single, left]
  push_cast at a h ⊢
  rw [abs_le] at a h ⊢
  constructor <;> linarith only [a.1,a.2,h.1,h.2]

/-- The per-atom errors are weighted by their masses, which sum to one.
The two marks may vanish. -/
theorem message_error (b : ℕ) (hp : p ∈ Icc (0 : ℚ) 1) (hx : x ∈ Icc (0 : ℚ) 1)
    (hy : y ∈ Icc (0 : ℚ) 1) :
    |(messageBits b ⟨p,x,y⟩ : ℝ) - entropy p x y| ≤ unitError b := by
  let z : Point ℚ := ⟨p,x,y⟩
  have d : (1-p)*x ∈ Icc (0 : ℚ) 1 := ⟨mul_nonneg (sub_nonneg.mpr hp.2) hx.1,
    (mul_le_of_le_one_left hx.1 (sub_le_self _ hp.1)).trans hx.2⟩
  have m : 0 ≤ z.mass ∧ z.mass ≤ 1/2 :=
    ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr d.2) hy.1) zero_le_two,
      div_le_div_of_nonneg_right ((mul_le_of_le_one_left hy.1
        (sub_le_self _ d.1)).trans hy.2) zero_le_two⟩
  have a := atomBits_error b (div_nonneg hx.1 zero_le_two)
  have c := atomBits_error b m.1
  have i : 0 ≤ z.quiet := by
    change 0 ≤ 1 - x/2 - z.mass
    linarith only [hx.2,m.2]
  have e := atomBits_error b i
  have k := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a c)) e)
  simp only [z,Point.mass,Point.quiet,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
    Rat.cast_ofNat] at k
  simp only [messageBits,entropy,second,Point.quiet,Point.mass,Rat.cast_add]
  convert k using 1
  · congr 1; ring
  ring

end Rati.Condensation.NoisyParity.Masks.Priority.Search
