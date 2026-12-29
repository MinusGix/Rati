/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityDistortionProduct

/-!
# Two forecasts fitted to the observed fraction of disagreements

Use the posterior channel of the two-guess construction. At or
above half disagreements use independent guesses. The fitted
channel depends only on the empirical frequency and target.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Distortion

abbrev BitPair := Bool × Bool

def cap (u : ℝ) := min u (1/2)

structure Fit (u t : ℝ) where
  r : ℝ
  hr : r ∈ Ioo (0 : ℝ) 1
  ht : t ∈ Ioo (0 : ℝ) 1
  hq : cap u ∈ Ioo (0 : ℝ) 1
  mix : 2 * t * (1-t) + (1-2*t)^2 * r = cap u
  clipped : cap u = u ∨ cap u = 1/2 ∧ r = 1/2

variable {u t : ℝ}

theorem fit_of_mix (ht' : t ∈ Ioo (0 : ℝ) 1) (h : t ≤ u) (mix : 2 * t * (1 - t) < u) :
    Nonempty (Fit u t) := by
  have ht := ht'.1
  rcases le_or_gt (1/2 : ℝ) u with hi | lo
  · have hk : cap u = 1/2 := min_eq_right hi
    exact ⟨⟨1/2,by norm_num,ht',by rw [hk]; norm_num,by rw [hk]; ring,
      .inr ⟨hk,rfl⟩⟩⟩
  have hk : cap u = u := min_eq_left lo.le
  let r := (u-2*t*(1-t))/(1-2*t)^2
  have pos : 0 < 1-2*t := by linarith
  have less : r < 1 := by
    unfold r
    rw [div_lt_iff₀ (pow_pos pos 2)]
    nlinarith only [lo,sq_nonneg (1-2*t)]
  have more : 0 < r := div_pos (sub_pos.mpr mix) (pow_pos pos 2)
  refine ⟨⟨r,⟨more,less⟩,ht',by rw [hk];constructor <;> linarith,?_,.inl hk⟩⟩
  rw [hk,mul_div_cancel₀ _ (pow_pos pos 2).ne']
  ring

theorem fit (hu : u ≤ 1) (ht : 0 < t) (h : t ≤ u / 2) : Nonempty (Fit u t) :=
  fit_of_mix ⟨ht,by linarith⟩ (by linarith) (by nlinarith)

namespace Fit

variable (g : Fit u t)

theorem prior_pos {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (b : BitPair) : 0 < Distortion.prior v b := by
  unfold Distortion.prior
  split <;> linarith only [hv.1,hv.2]

def guess : Law BitPair where
  p := ⟨Distortion.prior g.r,fun b => (prior_pos g.hr b).le,by
    norm_num [Distortion.prior,Fintype.sum_prod_type,BitPair]; ring⟩
  pos := prior_pos g.hr

include g in
theorem blur_pos (b a : Bool) : 0 < blur t b a := by
  unfold blur
  split <;> linarith only [g.ht.1,g.ht.2]

def weight (a b : BitPair) :=
  Distortion.prior g.r b * blur t b.1 a.1 * blur t b.2 a.2 / Distortion.prior (cap u) a

theorem weight_pos (a b : BitPair) : 0 < g.weight a b :=
  div_pos (mul_pos (mul_pos (prior_pos g.hr b) (g.blur_pos _ _))
    (g.blur_pos _ _)) (prior_pos g.hq a)

theorem weight_sum (a : BitPair) : ∑ b, g.weight a b = 1 := by
  unfold weight
  rw [← Finset.sum_div,div_eq_iff (prior_pos g.hq a).ne']
  obtain ⟨i,j⟩ := a
  cases i <;> cases j <;> norm_num [BitPair,Fintype.sum_prod_type,Distortion.prior,blur] <;>
    linarith only [g.mix]

def row (a : BitPair) : Law BitPair where
  p := ⟨g.weight a,fun b => (g.weight_pos a b).le,g.weight_sum a⟩
  pos := g.weight_pos a

end Fit

end Rati.Condensation.NoisyParity.Words.Fitted
