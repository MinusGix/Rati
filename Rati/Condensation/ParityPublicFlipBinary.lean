/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicFlipTests

/-!
# Exact binary and ternary optima for flips versus erasures

A third action is strictly useful precisely when both rates
are interior and the flip breakpoint is outside the prior band.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel TwoState

variable (n : Noise) {u v ε : ℝ} (hu : u ∈ Icc 0 (1 / 2 : ℝ))
    (hv : v ∈ Icc 0 (1 / 2 : ℝ))

theorem binary_bound (h : span n * u ≤ room n)
    (b : advantage n u v / charge n u ≤ ε) (d : edgeValue n u v ≤ ε) :
    ε ∈ upperBounds (values n Bool (noisy n hu) (missing n hv)) := by
  have q := zero_lt_one.trans_le ((charge_one n u).mpr h)
  have p := (div_nonneg (advantage_nonneg n hu hv) q.le).trans b
  apply (binary_iff n (noisy_available n hu) (missing_available n hv)).mpr
  intro w f
  rw [noisy_diagonal,missing_diagonal]
  let t := w false / (1 - n.p)
  have m := mass_pos n
  have l : (1 - n.p) * t = w false := mul_div_cancel₀ _ m.ne'
  have r : (1 - n.p) * (1 - t) = w true := by rw [mul_sub,l]; linarith only [f.2]
  have g (i) : 0 < w i := by cases i <;> linarith only [f.1.1,f.1.2,f.2,n.small]
  have a : t ∈ Icc 0 1 := ⟨div_nonneg (g false).le m.le,
    (div_le_one m).mpr (by linarith only [f.2,g true])⟩
  have j : t / w false = 1 / (1 - n.p) :=
    (div_eq_div_iff (g false).ne' m.ne').mpr (by linarith only [l])
  have k : (1 - t) / w true = 1 / (1 - n.p) :=
    (div_eq_div_iff (g true).ne' m.ne').mpr (by linarith only [r])
  rw [binary_iff_tests _ _ g a (j.trans k.symm)]
  refine ⟨p,?_,?_⟩
  · rw [TwoState.factor,j,k,max_self,one_div,le_inv_mul_iff₀ m]
    exact (band_bound n hu hv h (by rw [l]; exact f.1)).trans d
  have x : TwoState.peak (agreementFlip n.p) u v ≤ 2 * (1 - netFlip n u) * ε := by
    apply le_of_mul_le_mul_left _ m
    have e := (div_le_iff₀ q).mp b
    rw [scaled_peak]
    exact e.trans_eq (by rw [charge,← cross_cap]; ring)
  have z (i) : 2 * (1 - netFlip n u) ≤ (1 - netFlip n u) / w i := by
    apply (le_div_iff₀ (g i)).mpr
    have a : 0 ≤ 1 - netFlip n u := by
      unfold netFlip
      linarith only [(crossover_le (flip_range n) hu).2]
    linarith only [mul_le_mul_of_nonneg_left (band_le n f i) a]
  intro i
  have eq : flipped (flip_range n) hu = symmetric _ (crossover_mem (flip_range n) hu) :=
    cascade _ _
  cases i
  · rw [show cut (flipped (flip_range n) hu) false = _ from
      (congrArg (cut · false) eq).trans (cut_false _),left_peak]
    exact x.trans (mul_le_mul_of_nonneg_right ((z true).trans (le_max_right _ _)) p)
  rw [show cut (flipped (flip_range n) hu) true = _ from
    (congrArg (cut · true) eq).trans (cut_true _),right_peak]
  exact x.trans (mul_le_mul_of_nonneg_right ((z false).trans (le_max_left _ _)) p)

def binaryValue (u v : ℝ) :=
  if span n * u ≤ room n then max (advantage n u v / charge n u) (edgeValue n u v)
  else advantage n u v

theorem binary :
    IsGreatest (values n Bool (noisy n hu) (missing n hv)) (binaryValue n u v) := by
  have e := cut_value n hu hv
  unfold binaryValue
  split
  next h =>
    rw [max_eq_right ((charge_one n u).mpr h)] at e
    refine ⟨?_,binary_bound n hu hv h (le_max_left _ _) (le_max_right _ _)⟩
    rcases le_total (advantage n u v / charge n u) (edgeValue n u v) with a|a
    · rw [max_eq_right a]
      exact edge_value n hu hv h
    rwa [max_eq_left a]
  next h =>
    rw [max_eq_left (le_of_not_ge (mt (charge_one n u).mp h)),div_one] at e
    exact ⟨e,fun _ f => (full n hu hv).2 (subset n _ f)⟩

theorem strict_binary (x : 0 < u) (y : 0 < v) (z : v < 1 / 2) :
    binaryValue n u v < advantage n u v ↔ span n * u < room n := by
  have p : 0 < advantage n u v := mul_pos (mul_pos (span_pos n) x) (by linarith only [z])
  unfold binaryValue
  split
  next h =>
    constructor
    · intro g
      by_contra! f
      have j : charge n u = 1 := by rw [charge,h.antisymm f]; ring
      rw [j,div_one] at g
      exact ((le_max_left _ _).not_gt g)
    intro f
    apply max_lt
    · exact div_lt_self p (by unfold charge; linarith only [f])
    unfold edgeValue advantage
    linarith only [mul_lt_mul_of_pos_left f y]
  next h => simp [(not_le.mp h).not_gt]

end Rati.Condensation.NoisyParity.Words.Public
