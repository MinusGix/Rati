/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPriority
import Rati.Condensation.RationalEntropy

/-!
# Bracketing the priority intersection

The same two middle biases put both singleton costs above their targets
at the lower endpoint and below at the upper endpoint. The entropy test
changes sign as well. All comparisons reduce to rational inequalities.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Rati.Condensation.Bracket

def pLo : ℚ := 0.15895568287411
def pHi : ℚ := 0.15895568287412
def qLo : ℚ := 0.126736992994734
def qMid : ℚ := 0.126736992994738
def qHi : ℚ := 0.126736992994741
def rLo : ℚ := 0.147185985744091
def rMid : ℚ := 0.147185985744097
def rHi : ℚ := 0.147185985744101

/- These same intervals also check arbitrary proposed mark probabilities
against the unrestricted optimum in ParityTrial. -/
namespace Trial

def firstB (p q r : ℚ) :=
  scale (1/2) (add (binary (p*r)) (scale (1-q) (binary ((1-p)*r))))

def otherB (p q : ℚ) :=
  scale (1/2) (add (binary (p*q)) (binary ((1-p)*q)))

def totalB (p q r : ℚ) :=
  let s := q/2
  let t := (1-(1-p)*q)*r/2
  add (add (atom s) (atom t)) (atom (1-s-t))

theorem estimates (p q r : ℚ) (hp : p ∈ Set.Ioo (0 : ℚ) 1)
    (hq : q ∈ Set.Ioo (0 : ℚ) 1) (hr : r ∈ Set.Ioo (0 : ℚ) 1) :
    Holds (firstB p q r) (left p q r) ∧ Holds (otherB p q) (side p q) ∧
    Holds (totalB p q r) (entropy p q r) ∧ Holds (scale (1/2) (binary p)) (binEntropy p / 2) := by
  have mult {x y : ℚ} (hx : x ∈ Set.Ioo (0 : ℚ) 1) (hy : y ∈ Set.Ioo (0 : ℚ) 1) :
      x*y ∈ Set.Ioo (0 : ℚ) 1 :=
    ⟨mul_pos hx.1 hy.1, (mul_lt_mul_of_pos_right hx.2 hy.1).trans_le (by simpa using hy.2.le)⟩
  have sub {x : ℚ} (hx : x ∈ Set.Ioo (0 : ℚ) 1) :
      1-x ∈ Set.Ioo (0 : ℚ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  have div2 {x : ℝ} {a : Bounds} (h : Holds a x) : Holds (scale (1/2) a) (x / 2) := by
    rw [show x / 2 = ((1/2 : ℚ) : ℝ) * x by push_cast; ring]
    exact h.scale (by norm_num)
  have ht := mult (sub (mult (sub hp) hq)) hr
  refine ⟨?_, ?_, ?_, div2 (binary_spec hp)⟩
  · simpa only [firstB, left, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] using
      div2 ((binary_spec (mult hp hr)).add
        ((binary_spec (mult (sub hp) hr)).scale (sub hq).1.le))
  · simpa only [otherB, side, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] using
      div2 ((binary_spec (mult hp hq)).add (binary_spec (mult (sub hp) hq)))
  · have top : 0 < 1 - q/2 - (1-(1-p)*q)*r/2 := by linarith only [ht.2, hq.2]
    simpa only [totalB, entropy, second, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_div,
      Rat.cast_ofNat] using ((atom_spec (half_pos hq.1)).add
        (atom_spec (half_pos ht.1))).add (atom_spec top)

theorem two : Holds (ln 2) (log 2) := by
  simpa only [Rat.cast_ofNat] using ln_spec (show (0 : ℚ) < 2 by norm_num)

end Trial

open Trial

theorem lower_corner :
    left pLo qLo rLo < binEntropy pLo / 2 ∧ side pLo qLo < binEntropy pLo / 2 := by
  obtain ⟨a,b,_,t⟩ := estimates pLo qLo rLo
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨a.lt t (by decide +kernel), b.lt t (by decide +kernel)⟩

theorem upper_corner :
    binEntropy pHi / 2 < left pHi qHi rHi ∧ binEntropy pHi / 2 < side pHi qHi := by
  obtain ⟨a,b,_,t⟩ := estimates pHi qHi rHi
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t.lt a (by decide +kernel), t.lt b (by decide +kernel)⟩

theorem lower_test :
    binEntropy pLo / 2 < left pLo qMid rMid ∧ binEntropy pLo / 2 < side pLo qMid ∧
      entropy pLo qMid rMid + binEntropy pLo / 2 < log 2 := by
  obtain ⟨a,b,e,t⟩ := estimates pLo qMid rMid
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨t.lt a (by decide +kernel), t.lt b (by decide +kernel),
    (e.add t).lt two (by decide +kernel)⟩

theorem upper_test :
    left pHi qMid rMid < binEntropy pHi / 2 ∧ side pHi qMid < binEntropy pHi / 2 ∧
      log 2 < entropy pHi qMid rMid + binEntropy pHi / 2 := by
  obtain ⟨a,b,e,t⟩ := estimates pHi qMid rMid
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨a.lt t (by decide +kernel), b.lt t (by decide +kernel),
    two.lt (e.add t) (by decide +kernel)⟩

theorem and_branch : 3 * binEntropy 0.17 < 2 * log 2 := by
  have h := ((binary_spec (show (0.17 : ℚ) ∈ Set.Ioo 0 1 by decide +kernel)).scale
    (by norm_num : (0 : ℚ) ≤ 3)).lt (two.scale (by norm_num : (0 : ℚ) ≤ 2)) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem surprise : binEntropy pHi < -log (1-0.356) := by
  have h := (binary_spec (show pHi ∈ Set.Ioo (0 : ℚ) 1 by decide +kernel)).lt
    (ln_spec (show 0 < (1-0.356 : ℚ) by decide +kernel)).neg (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem single_bound :
    3/2 * binEntropy 0.16 + binEntropy (0.15 / 2) < log 2 + side 0.11 0.15 := by
  have a := (binary_spec (show (0.16 : ℚ) ∈ Set.Ioo 0 1 by decide +kernel)).scale
    (show (0 : ℚ) ≤ 3/2 by norm_num)
  have b := binary_spec (show (0.15 / 2 : ℚ) ∈ Set.Ioo 0 1 by decide +kernel)
  have c := (estimates 0.11 0.15 0.15 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)).2.1
  have h := (a.add b).lt (two.add c) (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- A small rational example strictly inside the interval between 0.11 and 0.17. -/
theorem eighth_seventh : cost 0.16 (1/8) (1/7) < binEntropy 0.16 / 2 := by
  obtain ⟨a,b,e,t⟩ := estimates 0.16 (1/8) (1/7) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have ha := a.lt t (by decide +kernel)
  have hb := b.lt t (by decide +kernel)
  have hc := ((two.add a).add b).lt (((e.add t).add t).add t) (by decide +kernel)
  norm_num at ha hb hc ⊢
  rw [cost, max_lt_iff, max_lt_iff, joint]
  exact ⟨⟨ha,hb⟩, by linarith only [hc]⟩

end Rati.Condensation.NoisyParity.Masks.Priority
