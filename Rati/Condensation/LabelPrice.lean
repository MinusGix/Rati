/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelPlan
import Rati.Condensation.ViewPenalty

/-!
# Price of a forecast plan

The two extra entries pay for matching two scalar losses as
well as the moments of the states.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E}
    {d e : Draw (LabelRow F E n)} {η R C m : ℝ}
    {x : Bool → E → Bool} {H : ℝ} {y : Fin n → F} {v : Lot E n}

open TwoReader TwoReader.Experiment

def forecastCost (N n r : ℕ) := log ((listSize N n r : ℝ) + 2)

theorem forecast_nonneg (N n r : ℕ) : 0 ≤ forecastCost N n r :=
  log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) (listSize N n r)])

theorem Scale.forecast_le (s : Scale n r η) (N : ℕ) :
    forecastCost N n r + 2 * η * (n * log 2) ≤ (N + 7 : ℝ) * (n * modulus η) := by
  have l : (1 : ℝ) ≤ listSize N n r := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have e := log_le_log (show (0 : ℝ) < listSize N n r + 2 by positivity)
    (show (listSize N n r : ℝ) + 2 ≤ 3 * listSize N n r by linarith only [l])
  rw [log_mul (by norm_num) (zero_lt_one.trans_le l).ne'] at e
  have k : 2 * η * (n * log 2) ≤ 2 * (n * modulus η) := by
    rw [show 2 * η * (n * log 2) = 2 * (n * η) * log 2 by ring,s.ratio]
    exact (mul_le_of_le_one_right (by positivity)
      ((log_le_sub_one_of_pos zero_lt_two).trans (by norm_num))).trans
        (mul_le_mul_of_nonneg_left s.size zero_le_two)
  have b := s.list_le N
  unfold listCost at b
  unfold forecastCost
  linarith only [s.one,b,e,k,log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

def planCost (M N : ℕ) (C A : ℝ) :=
  A + linearCost M N C + (1 + log M) + 2 * (N + 7 : ℝ)

theorem Plan.code {D : Type} [Fintype D] {t : F → D} {I A : ℝ}
    (s : Scale n r η) (u : 0 ≤ A) (i : 0 ≤ I) (a : Mixture w P μ)
    (c : 1 ≤ C) (l : ∀ i z, μ.p z / (P i).p z ≤ C) (j : Function.Injective t)
    {Ω Q : Type} [Fintype Ω] {ν : Law Ω} {z : Ω → E} (p : ν.Push μ z) (q : Ω → Q)
    (b : μ.H id - ν.given z q = I) (f : ∀ i, ν.given (x i ∘ z) q = H)
    (h : Plan μ w P x n r η (exp (n * I + A * (n * modulus η)))
      (n * H + forecastCost (Fintype.card E) n r)) :
    ExactCode μ x (a.push.observe (t ∘ Sigma.fst)) n r
      (price x p q + planCost (Fintype.card F) (Fintype.card E) C A * modulus η) := by
  obtain ⟨d,m,g,L,B⟩ := h.build a c l (exp_pos _).le s.mem
  have nn := s.mem.1
  have w' := Fintype.card_pos_iff.mpr w.nonempty
  have e' := Fintype.card_pos_iff.mpr μ.nonempty
  have k := s.capped_le w' e' i c (mul_nonneg u (zero_le_one.trans s.one))
  let J := forecastCost (Fintype.card E) n r + 2 * η * (n * log 2)
  refine m.code a j g p q x (j := J) (u := d.cost - n * I)
    (add_nonneg (forecast_nonneg _ _ _) (by positivity)) ?_ (fun i => ?_) ?_
  · rw [b,add_sub_cancel]
  · unfold J
    rw [f,← add_assoc]
    exact B i
  unfold J planCost
  linarith only [k,L,s.reserve_le w',s.forecast_le (Fintype.card E),
    list_nonneg (Fintype.card F) n r]

end Rati.Condensation.Law.Marginal
