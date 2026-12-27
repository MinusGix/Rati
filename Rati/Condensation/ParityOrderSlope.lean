/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderChannel

/-!
# A linear lower bound even for the distinguished bit

The average support defect can vanish. Then the decision sets
determine the entire posterior law and the peak bound is strict.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

open Rati.Math

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {D Y : Type} [Fintype S] [Fintype D] {K : Channel State D ℝ}
    {h : ν.Push ((square p).iid n) z} {d : F → Fin n → D} {y : Bool → F → Y}

def maxInfo := log ((2 - 3 * p.p) / (1 - p.p))

theorem peak_eq (i : Bool) : Local.peak (square p) (raised p i).p.prob = maxInfo p := by
  let q := (2 - 3 * p.p) / (1 - p.p)
  have w : 0 < 1 - p.p := by linarith only [p.small]
  have b : 1 ≤ q := (one_le_div w).mpr (by linarith only [p.small])
  have j : (raised p i).p (i,i) / (square p).p (i,i) = q := by
    change spike p i (i,i) / cell p i i = _
    simp only [q,spike,cell,↓reduceIte]
    field_simp
  refine congrArg log (le_antisymm (max_le b (finMax_le_iff.mpr ?_))
    (le_max_of_le_right (j.symm.trans_le
      (le_finMax (fun x => (raised p i).p x / (square p).p x) (i,i)))))
  rintro ⟨x,y⟩
  by_cases e : (x,y) = (i,i)
  · rw [e]
    exact j.le
  refine le_trans ((div_le_one ((square p).pos (x,y))).mpr ?_) b
  change spike p i (x,y) ≤ cell p x y
  rw [spike,ite_eq_right e,cell]
  split <;> linarith only [p.small]

theorem common_lt_maxInfo : common p < maxInfo p := (raised_peak p false).trans_eq (peak_eq p _)

theorem bit_statistics (e : K.decisions = (bitChannel p).decisions) :
    (square p).posteriorMean K (mean (square p)) = common p ∧
    (square p).posteriorMean K (Local.peak (square p)) = maxInfo p := by
  rw [(square p).posteriorMean_eq e,(square p).posteriorMean_eq e,bitChannel,
    Push.posteriorMean,Push.posteriorMean]
  constructor
  · refine Eq.trans ?_ ((triple p).p.expect_const _)
    apply ProbDist.expect_congr
    intro a
    obtain ⟨b,w⟩ := triple_extremal p a
    rw [Function.comp_apply,Function.comp_apply,w]
    exact raised_mean p b
  refine Eq.trans ?_ ((triple p).p.expect_const _)
  apply ProbDist.expect_congr
  intro a
  obtain ⟨b,w⟩ := triple_extremal p a
  rw [Function.comp_apply,Function.comp_apply,w]
  exact peak_eq p b

def bitSlope := (2 * price p - 1) * (maxInfo p - common p) / (2 * price p)

theorem bitSlope_pos : 0 < bitSlope p :=
  div_pos (mul_pos (coeff_pos p) (sub_pos.mpr (common_lt_maxInfo p)))
    (mul_pos zero_lt_two (price_pos p))

theorem bit_bound (e : K.decisions = (bitChannel p).decisions)
    (a : h.ExactViews s d K r) (u : 1 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    (r-1 : ℕ) * bitSlope p ≤ objective ν y s - n * binaryRate p.p := by
  have w := (finite_bounds p a u b f g).2
  obtain ⟨l,m⟩ := bit_statistics p e
  rw [l,m,(channelDefect_spec p K).2.mpr e] at w
  rw [bitSlope,← mul_div_assoc]
  apply (div_le_iff₀' (mul_pos zero_lt_two (price_pos p))).mpr
  linarith only [w]

open Classical in
def slope (K : Channel State D ℝ) : ℝ :=
  if channelDefect p K = 0 then bitSlope p else channelDefect p K

theorem slope_pos (K : Channel State D ℝ) : 0 < slope p K := by
  unfold slope
  split
  · exact bitSlope_pos p
  next e => exact lt_of_le_of_ne (channelDefect_spec p K).1 (Ne.symm e)

/-- Each fixed experiment costs a positive amount per further
position. There is no restriction on its number of columns. -/
theorem linear (a : h.ExactViews s d K r) (u : 1 ≤ r) (b : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    (r-1 : ℕ) * slope p K ≤ objective ν y s - n * binaryRate p.p := by
  unfold slope
  split
  next e => exact bit_bound p ((channelDefect_spec p K).2.mp e) a u b f g
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le r 1))
    (channelDefect_spec p K).1).trans (finite_bounds p a u b f g).1

end Rati.Condensation.NoisyParity.Words.Order
