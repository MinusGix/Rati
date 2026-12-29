/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.OptimalLift
import Rati.Condensation.LiftStability
import Rati.Condensation.HistogramRate

/-!
# A supporting quadratic for the two-reader rate

With the two private charges pinned, each coalition gives the same
linear term. Only two entropy remainders are needed, one for the
source and one for its extension.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative SignedLift

variable {E F S X : Type} [Fintype E] [Fintype F] {ν ξ : Law F} {μ ρ : Law E}
    {p : F → E} {s : F → S} {x : Bool → E → X} {K : E → F → ℝ}

def linearCost (μ : Law E) (ν : Law F) (p : F → E) (x : Bool → E → X) (s : F → S)
    (K : E → F → ℝ) (a : E) :=
  surprise μ id a - (∑ b, K a b * ν.charge p s b) +
    surprise μ (reports x) a - surprise μ (x false) a - surprise μ (x true) a

theorem linear_mean (x : Bool → E → X) (s : F → S)
    (p : F → E) (μ : Law E) (ν : Law F) (u : ξ.p.prob = lift K ρ.p) :
    ρ.p.expect (linearCost μ ν p x s K) =
      ρ.p.expect (surprise μ id) - ξ.p.expect (ν.charge p s) +
        ρ.p.expect (surprise μ (reports x)) -
        ρ.p.expect (surprise μ (x false)) - ρ.p.expect (surprise μ (x true)) := by
  have k : ξ.p.expect (ν.charge p s) =
      ρ.p.expect (fun a => ∑ b, K a b * ν.charge p s b) := by
    rw [← SignedLift.eval,u.symm]
    rfl
  rw [k]
  unfold linearCost
  rw [expect_sub,expect_sub,expect_add,expect_sub]

theorem linear_center (h : ν.Push μ p) (o : price x h s = singleRate μ x)
    (k : SignedLift μ ν p K) :
    μ.p.expect (linearCost μ ν p x s K) = singleRate μ x := by
  rw [linear_mean x s p μ ν (show ν.p.prob = lift K μ.p from (funext k.center).symm),
    average_surprise,expect_charge,average_surprise,average_surprise,average_surprise]
  have eq (i) := target_mean h o i
  unfold target at eq
  simp only [expect_sub,average_surprise,bill,expect_charge] at eq
  rw [← o,price_rates]
  simp only [← eq,Bool.not_false,Bool.not_true]
  symm
  exact le_antisymm (max_le (max_le (by linarith) (by linarith)) (by linarith))
    (le_max_of_le_right (by linarith))

theorem linear_upper (μ : Law E) (ν : Law F) (h : ξ.Push ρ p)
    (u : ξ.p.prob = lift K ρ.p)
    (eq : ∀ a i, ∑ b, K a b * bill ν x p s i b = target μ x i a) :
    price x h s ≤ ρ.p.expect (linearCost μ ν p x s K) +
      chi ρ.p.prob μ.p.prob + chi ξ.p.prob ν.p.prob := by
  have side (i) : ξ.given (x i ∘ p) s ≤ ρ.p.expect (surprise μ (reports x)) -
      ρ.p.expect (surprise μ (x (!i))) := by
    have z := ν.given_le_charge ξ id (x i ∘ p) s
    simp only [comp_id] at z
    refine z.trans_eq ?_
    change (∑ b, ξ.p.prob b * bill ν x p s i b) = _
    rw [u,SignedLift.eval]
    simp only [eq,target,expect_sub]
  have base {A : Type} (y : E → A) : ρ.p.expect (surprise μ y) - ρ.H y ≤
      chi ρ.p.prob μ.p.prob :=
    (surprise_lower μ ρ y).trans (divergence_le_chi μ ρ)
  rw [linear_mean x s p μ ν u,Experiment.price_iff]
  have a := side false
  have b := side true
  simp only [Bool.not_false,Bool.not_true] at a b
  have c := charge_lower ν ξ p s
  have d := surprise_upper μ ρ id
  exact ⟨by linarith only [a,c,d,base (x false)],by linarith only [b,c,d,base (x true)],
    by linarith only [a,b,c,d,base (reports x)]⟩

/-- A global upper estimate at any positive law. The new distribution
may have zeros. Neither differentiability nor uniqueness of the optimum
is required. -/
theorem rate_tangent (μ : Law E) (x : Bool → E → X) :
    ∃ (l : E → ℝ) (C : ℝ), 0 ≤ C ∧ μ.p.expect l = singleRate μ x ∧
      ∀ q : ProbDist E ℝ, rate x q ≤ q.expect l + C * chi q.prob μ.p.prob := by
  obtain ⟨F,_,ν,p,s,h,o⟩ := floor_attained μ x
  obtain ⟨K,k,eq⟩ := optimal_lift h o
  let l := linearCost μ ν p x s K
  have := μ.nonempty
  obtain ⟨e,_,low⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  let M := max 1 (log (Fintype.card E) - l e)
  have one : 1 ≤ M := le_max_left _ _
  let C := normBound μ ν K
  have c : 0 ≤ C := normBound_nonneg _ _ _
  have m : 0 ≤ M := zero_le_one.trans one
  refine ⟨l,1 + M*C,by positivity,linear_center h o k,fun q => ?_⟩
  have v := chi_nonneg μ q.prob
  have t := mul_le_mul_of_nonneg_right one (mul_nonneg c v)
  rcases k.stable q with ⟨ρ,ξ,rfl,u,g,b⟩|b
  · rw [rate_positive]
    refine (price_floor _ g s).trans ((linear_upper μ ν g u eq).trans ?_)
    change _ ≤ C * _ at b
    unfold l
    linarith only [t,b]
  have y : l e ≤ q.expect l :=
    (q.expect_const (l e)).symm.trans_le (q.expect_mono (fun a => low a (Finset.mem_univ _)))
  have cost : log (Fintype.card E) - l e ≤ M := le_max_right _ _
  change 1 ≤ C * _ at b
  refine (rate_bounds x q).2.trans ?_
  linarith only [mul_le_mul_of_nonneg_left b m,cost,y,v]

end Rati.Condensation.TwoReader.Histogram
