/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesWeights
import Rati.Condensation.ParityInteractiveCopiesForecast

/-!
# What part of the worst loss survives information about the prior?
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning
namespace Uncertain

abbrev Priors := Set (ProbDist (Bool × Bool) ℝ)

/-- On the row where the first bit is marked, total mass is at
most t and disagreement mass at most d. At total t, every split
from the noisy source's proportion through d is possible. Outside
the row nothing is required. A single prior is permitted. -/
structure Range (n : Noise) (i : Binary.Report) (W : Priors) (t d : ℝ) : Prop where
  pos : 0 < t
  low : t * n.p ≤ d
  high : d ≤ t
  row : ∀ w ∈ W, w (i.1, i.1) + w (i.1, !i.1) ≤ t
  limit : ∀ w ∈ W, w (i.1, !i.1) ≤ d
  realizes : ∀ y ∈ Icc (t * n.p) d, ∃ w ∈ W, w (i.1, i.1) = t-y ∧ w (i.1, !i.1) = y

variable {n : Noise} {i : Binary.Report} {W : Priors} {t d : ℝ}
  (h : Range n i W t d)

include h in
theorem Range.positive : 0 < d := (mul_pos h.pos n.pos).trans_le h.low

include h in
theorem Range.nonempty : W.Nonempty := by
  obtain ⟨w,r,_⟩ := h.realizes d ⟨h.low,le_rfl⟩
  exact ⟨w,r⟩

/-- Fraction of the all-prior loss that is still possible. -/
def factor (q t d : ℝ) (m : Mode) :=
  let s := silencePair q m
  min t ((s false + s true) * d / s false)

def cost (q t d : ℝ) (m k : Mode) := factor q t d m * penalty q m k

def adjustments (q : ℝ) (i : Binary.Report) (W : Priors) (m : Mode) :=
  (fun w : ProbDist (Bool × Bool) ℝ =>
    adjustment q (w (i.1, i.1)) (w (i.1, !i.1)) m) '' W

/-- Every nonperfect answer needs at least the source's share of
disagreement to make silence equally likely in the two states. -/
theorem share (n : Noise) (m : Mode) (b : m ≠ .bit) (r : m ≠ .split) :
    let s := silencePair (rate n) m
    0 < s false ∧ 0 < s true ∧ n.p * (s false + s true) ≤ s false := by
  have x := (rate_mem n).1
  have y := (rate_mem n).2
  have p := mul_pos n.pos x
  have z : 0 < 1-rate n := by linarith only [y]
  have v := n.small
  have e := readable n
  cases m <;> simp [silencePair,silence,x,z] at b r ⊢ <;> nlinarith

include h

/-- The binding constraints are total marked mass and possible
disagreement mass. The attaining prior depends on the source answer,
but works against every alternative. -/
theorem greatest_factor (m : Mode) :
    IsGreatest (adjustments (rate n) i W m) (factor (rate n) t d m) := by
  by_cases z : m = .bit ∨ m = .split
  · have u := h.nonempty
    rcases z with rfl|rfl <;>
      simp [adjustments,adjustment,Channel.alignment,Channel.guessScale,factor,
        silencePair,silence,h.pos.le,u,IsGreatest,upperBounds]
  push Not at z
  let s := silencePair (rate n) m
  obtain ⟨p,q,v⟩ : 0 < s false ∧ 0 < s true ∧ n.p * (s false + s true) ≤ s false :=
    share n m z.1 z.2
  have k := add_pos p q
  let a := factor (rate n) t d m
  have u : a ≤ t := min_le_left _ _
  have j : t*n.p ≤ a * s false / (s false+s true) := by
    have f : a * s false = min (t * s false) ((s false+s true)*d) := by
      change min t ((s false+s true)*d / s false) * s false = _
      rw [min_mul_of_nonneg _ _ p.le,div_mul_cancel₀ _ p.ne']
    rw [le_div_iff₀ k,f]
    refine le_min ?_ ?_
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left v h.pos.le
    rw [mul_comm _ d]
    exact mul_le_mul_of_nonneg_right h.low k.le
  have l : a * s false / (s false+s true) ≤ d :=
    (div_le_iff₀ k).mpr (((le_div_iff₀ p).mp (min_le_right _ _)).trans_eq (mul_comm _ _))
  have pair (x y : ℝ) : adjustment (rate n) x y m =
      min (x/s true) (y/s false) * (s false+s true) := rfl
  constructor
  · obtain ⟨w,b,r,e⟩ := h.realizes _ ⟨j,l⟩
    refine ⟨w,b,?_⟩
    dsimp only
    rw [r,e,pair]
    change _ = a
    have f : a * s false / (s false + s true) / s false = a / (s false+s true) := by
      rw [div_right_comm,mul_div_cancel_right₀ _ p.ne']
    rw [f,min_eq_right,div_mul_cancel₀ _ k.ne']
    rw [le_div_iff₀ q,div_mul_eq_mul_div,le_sub_iff_add_le,← add_div,
      div_le_iff₀ k,← mul_add,add_comm (s true)]
    exact mul_le_mul_of_nonneg_right u k.le
  rintro _ ⟨w,b,rfl⟩
  dsimp only
  rw [pair]
  let g := min (w (i.1,i.1) / s true) (w (i.1,!i.1) / s false)
  have f : g * s true ≤ w (i.1,i.1) := (le_div_iff₀ q).mp (min_le_left _ _)
  have r : g * s false ≤ w (i.1,!i.1) := (le_div_iff₀ p).mp (min_le_right _ _)
  refine le_min ?_ ((le_div_iff₀ p).mpr ?_)
  · rw [mul_add,add_comm]
    exact (add_le_add f r).trans (h.row w b)
  change g * (s false + s true) * s false ≤ (s false + s true) * d
  rw [mul_comm g,mul_assoc]
  exact mul_le_mul_of_nonneg_left (r.trans (h.limit w b)) k.le

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
