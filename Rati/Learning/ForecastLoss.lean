/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ValueStorage

/-!
# How much value was lost in compressing a forecast?

Use the quadratic score already used to test a finite reference.
Losing one unit of this score costs exactly two units of mean
squared error between the two posteriors, on any alphabet.
-/

noncomputable section
namespace Rati.Learning.Channel.Forecast
open Set Rati.Math DecisionTest Filter
open scoped Topology

variable {Θ Y M : Type} [Fintype Θ] [Fintype Y] [Fintype M]
  (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ)

def score (p : ProbDist Θ ℝ) := reward p quadratic p

def ideal := (K.marginal π).expect fun y => score (K.reversal π y)

def offer (C : M → ProbDist Θ ℝ) (i : Θ) (m : M) := quadratic i (C m)

def error (q : ProbDist Θ ℝ) (p : Θ → ℝ) := (∑ i, (p i - q i)^2) / 2

omit [Fintype M] in
theorem gap (p : ProbDist Θ ℝ) (C : M → ProbDist Θ ℝ) (m : M) :
    score p - reward p (offer C) m = error (C m) p.prob :=
  quadratic_gap p (C m)

theorem error_nonneg (q : ProbDist Θ ℝ) (p : Θ → ℝ) : 0 ≤ error q p :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem error_zero (q p : ProbDist Θ ℝ) : error q p.prob = 0 ↔ p = q := by
  simp only [error, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sq_eq_zero_iff,
    sub_eq_zero, Finset.mem_univ, true_implies]
  exact ⟨fun h => ProbDist.ext (funext h), fun h _ => h ▸ rfl⟩

theorem ideal_payoff (G : Channel Y M ℝ) (C : M → ProbDist Θ ℝ) :
    ideal π K - (G.comp K).payoff (weighted π (offer C)) _root_.id =
      (K.marginal π).expect fun y =>
        (G y).expect fun m => error (C m) (K.reversal π y).prob := by
  rw [ideal, readout_payoff, ← ProbDist.expect_sub]
  apply ProbDist.expect_congr
  intro y
  simp only [← gap, ProbDist.expect_sub, ProbDist.expect_const, id_eq]

theorem own_payoff :
    K.payoff (weighted π (offer (K.reversal π).kernel)) _root_.id = ideal π K := by
  classical
  have v := ideal_payoff π K Channel.id (K.reversal π).kernel
  rw [id_comp] at v
  have z (y : Y) : error (K.reversal π y) (K.reversal π y).prob = 0 :=
    (error_zero _ _).mpr rfl
  simp only [show ∀ y : Y, (Channel.id : Channel Y Y ℝ) y = ProbDist.dirac y from fun _ => rfl,
    ProbDist.expect_dirac, z, ProbDist.expect_const] at v
  exact (sub_eq_zero.mp v).symm

/-- This identity holds for every randomized encoder. -/
theorem lost (G : Channel Y M ℝ) :
    ideal π K - ideal π (G.comp K) =
      (K.marginal π).expect fun y =>
        (G y).expect fun m => error ((G.comp K).reversal π m) (K.reversal π y).prob := by
  rw [← own_payoff π (G.comp K), ideal_payoff]

theorem monotone (G : Channel Y M ℝ) : ideal π (G.comp K) ≤ ideal π K := by
  rw [← sub_nonneg, lost]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ((K.marginal π).nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg ((G _).nonneg _) (error_nonneg _ _))

variable [Nonempty M]

def nearest (C : M → ProbDist Θ ℝ) (p : Θ → ℝ) := finMin fun m => error (C m) p

def distortion (C : M → ProbDist Θ ℝ) :=
  (K.marginal π).expect fun y => nearest C (K.reversal π y).prob

theorem score_gap (C : M → ProbDist Θ ℝ) :
    ideal π K - K.bayesValue π (offer C) = distortion π K C := by
  rw [ideal, value, ← ProbDist.expect_sub]
  apply ProbDist.expect_congr
  intro y
  let p := K.reversal π y
  obtain ⟨a, u⟩ := finMax_exists (reward p (offer C))
  obtain ⟨b, l⟩ := finMin_exists fun m => error (C m) p.prob
  apply le_antisymm
  · rw [nearest, l, ← gap]
    exact sub_le_sub_left (le_finMax _ _) _
  rw [u, gap]
  exact finMin_le _ _

theorem upper (C : M → ProbDist Θ ℝ) : K.bayesValue π (offer C) ≤ ideal π K := by
  rw [← sub_nonneg, score_gap]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ((K.marginal π).nonneg _)
    (le_finMin_iff.mpr fun _ => error_nonneg _ _)

theorem own [Nonempty Y] : K.bayesValue π (offer (K.reversal π).kernel) = ideal π K :=
  (upper _ _ _).antisymm (by rw [← own_payoff π K]; exact payoff_le_optimum _ _ _)

omit [Nonempty M] in
theorem lower [Nonempty Θ] [Nonempty Y] (L : Channel Θ M ℝ) :
    ideal π K - ideal π L ≤ L.deficiency K := by
  let C := (K.reversal π).kernel
  refine le_trans (sub_le_sub_left (upper π L C) _) ?_
  rw [← own π K]
  exact bayes_le_deficiency L K π fun i m => quadratic_unit i (C m)

end Rati.Learning.Channel.Forecast
