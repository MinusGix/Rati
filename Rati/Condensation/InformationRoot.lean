/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RootMoments
import Rati.Condensation.InformationGap
import Rati.Condensation.ExactEntropy
import Rati.Condensation.RootCode

/-!
# A square-root penalty for exact observations retaining the full information

The entropy estimate applies to every finite channel, including
channels with forbidden transitions. For one-draw minimizers its
positive constant depends only on the source and the reports.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Marginal

variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

theorem posterior_information (μ : Law E) (K : Channel E D ℝ) :
    μ.posteriorMean K (mean μ) = mutualInfo μ.p K := by
  obtain ⟨F,_,ν,p,d,h,rfl⟩ := μ.realize_channel K
  rw [h.posteriorMean,h.mutualInfo_observe]
  have b : ν.H p = μ.H id := h.H id
  exact (mean_average h d).trans (by linarith only [b,ν.given_swap p d])

section

variable [Nonempty E]

theorem root_entropy [Fintype S] {h : ν.Push (μ.iid n) z} {d : F → Fin n → D}
    (a : h.ExactViews s d K r) (l : 3 ≤ r) (k : r ≤ n) :
    n * mutualInfo μ.p K +
      √((n:ℝ) * r / 8) * (leastMass μ * μ.posteriorMean K (spread μ)) ≤ ν.H s := by
  have u : 1 ≤ r := by omega
  have b := ν.p.expect_mono ((a.independent u).root_spread h l k)
  have t (i : Fin n) :
      ν.p.expect (fun w => mean μ (post ν z s w i) + stepSize n r *
        (leastMass μ * (peak μ (post ν z s w i) - mean μ (post ν z s w i)))) =
      mutualInfo μ.p K + stepSize n r * (leastMass μ * μ.posteriorMean K (spread μ)) := by
    rw [ProbDist.expect_add,ProbDist.expect_const_mul,ProbDist.expect_const_mul,
      a.statistic u i (mean μ),posterior_information]
    exact congrArg (fun y => stepSize n r * (leastMass μ * y)) (a.statistic u i (spread μ))
      |> congrArg (mutualInfo μ.p K + ·)
  rw [← ν.sum_expect] at b
  simp only [t,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  rw [mul_add,← mul_assoc,stepSize_eq (show 0 < n by omega)] at b
  exact b

theorem direct_spread (μ : Law E) (x : Bool → E → X) (no : ¬ HasPerfect x μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {D : Type} [Fintype D] {K : Channel E D ℝ},
      directPrice μ x K < singleRate μ x + δ → δ ≤ μ.posteriorMean K (spread μ) := by
  obtain ⟨δ,b,c⟩ := near_peak μ x (singleRate_pos μ x no)
  refine ⟨δ,b,fun {D} _ {K} l => ?_⟩
  obtain ⟨F,_,ν,p,t,h,rfl⟩ := μ.realize_channel K
  rw [direct_observe] at l
  rw [h.posteriorMean]
  exact c h t l

end

theorem root_deficit (no : ¬ HasPerfect x μ) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ {n r : ℕ}, 3 ≤ r → r ≤ n →
      ∀ {D : Type} [Fintype D] {K : Channel E D ℝ} {v : ℝ},
        directPrice μ x K < singleRate μ x + δ → ExactCode μ x K n r v →
        singleRate μ x * (c * √((r:ℝ) / n) -
          (singleRate μ x + info μ x - mutualInfo μ.p K)) ≤
            (v - singleRate μ x) * (singleRate μ x + info μ x) := by
  have : Nonempty E := μ.nonempty
  obtain ⟨δ,p,g⟩ := direct_spread μ x no
  have w := leastMass_pos μ
  refine ⟨leastMass μ * δ / √8,δ,by positivity,p,fun {n r} l k {D} _ {K v} b a => ?_⟩
  obtain ⟨F,S,i,j,ν,z,s,d,h,f,t⟩ := a
  have y : 0 < n := by omega
  have o : 0 < (n:ℝ) := Nat.cast_pos.mpr y
  have u := (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (g b) w.le) (sqrt_nonneg _))).trans (root_entropy t l k)
  rw [sqrt_div (by positivity),← root_ratio o] at u
  have d₁ := word_entropy_pin x h y s
  have hi := mul_le_mul_of_nonneg_right f (add_nonneg (singleRate_nonneg μ x) (nonneg_info μ x))
  apply le_of_mul_le_mul_left _ o
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [d₁,hi,mul_le_mul_of_nonneg_left u (singleRate_nonneg μ x)]

/-- Every minimizing channel incurs a square-root overhead once
the observer sees triples. The same constant works for all such channels. -/
theorem root_gap (no : ¬ HasPerfect x μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 3 ≤ r → r ≤ n →
      ∀ {D : Type} [Fintype D] {K : Channel E D ℝ} {v : ℝ},
        directPrice μ x K = singleRate μ x → ExactCode μ x K n r v →
        singleRate μ x + c * √((r:ℝ) / n) ≤ v := by
  obtain ⟨c,δ,u,p,g⟩ := root_deficit no
  have t := singleRate_pos μ x no
  have w := add_pos_of_pos_of_nonneg t (nonneg_info μ x)
  refine ⟨singleRate μ x * c / (singleRate μ x + info μ x),
    div_pos (mul_pos t u) w,fun {n r} l k {D} _ {K v} b a => ?_⟩
  have m := g l k (b.trans_lt (lt_add_of_pos_right _ p)) a
  rw [direct_pin b,sub_self,sub_zero,← mul_assoc] at m
  rw [← le_sub_iff_add_le',div_mul_eq_mul_div]
  exact (div_le_iff₀ w).mpr m

theorem root_gap_on (no : ¬ HasPerfect x μ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, 3 ≤ r → r ≤ n →
      ∀ {D F Y : Type} [Fintype D] [Fintype F] {K : Channel E D ℝ} {v : ℝ}
        {ν : Law F} {z : F → Fin n → E} {h : ν.Push (μ.iid n) z} {y : Bool → F → Y},
        (∀ i, FactorsThrough (words n x i ∘ z) (y i)) →
        info ν y ≤ info (μ.iid n) (words n x) →
        directPrice μ x K = singleRate μ x → ExactCodeOn h y K r v →
        singleRate μ x + c * √((r:ℝ) / n) ≤ v := by
  obtain ⟨c,p,b⟩ := root_gap no
  refine ⟨retained μ x * c,mul_pos (retained_pos μ x no) p,
    fun {_ _} l k {_ _ _} _ _ {_ _ _ _ _ _} f g w a => ?_⟩
  rw [mul_assoc]
  exact a.transfer no (by omega) f g fun t => b l k w t

end Rati.Condensation.TwoReader.Experiment
