/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceOrders
import RatiSLT.OptimalRate

/-! # A family of decision problems on a common experiment

The information assumptions concern only the data laws and the
endpoint. Each profile can choose its own prior and price. The
benchmark is that profile's own optimal Bayes regret.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
open Asymptotics ConfidenceRadius
variable {T F : ℕ → ℝ}

/-- Confidence tests at each moderate level, including any constant multiple. -/
structure ModerateTests (P : ∀ n, LawFamily W (Y n)) (x : W) (K : W → ℝ)
    (T : ℕ → ℝ) : Prop where
  grows : Tendsto T atTop atTop
  scale : ∀ {U : ℕ → ℝ}, Moderate T U → ∀ c > (0 : ℝ),
    ConfidenceScale P x K (fun n => c * U n) (resolution T U c)

variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] {D : PricedChoice W}

/-- A prior and price in the subcritical regime with negligible boundary cost. -/
structure RiskProfile (D : PricedChoice W) (K : W → ℝ) (T : ℕ → ℝ) where
  prior : ProbabilityMeasure W
  price : ℕ → ℝ
  power : ℝ
  index : ℝ
  atom : 0 < (prior : Measure W).real {D.endpoint}
  positive : 0 < power
  volume : HasLLCExponentsOn (weightedPrior (prior : Measure W) D.costly) univ K power index
  grows : Tendsto price atTop atTop
  learns : Tendsto (priced price T power index) atTop (𝓝 0)
  boundary : (fun n => D.blindTail (prior : Measure W) (price n / 2))
    =o[atTop] rate price T power index

namespace RiskProfile

variable (A : RiskProfile D K T)

def level := budget A.price T A.power A.index

def ownRate := rate A.price T A.power A.index

def atLevel (U : ℕ → ℝ) := cost A.price T A.power A.index U

def risk (P : ∀ n, LawFamily W (Y n)) (d : ∀ n, Y n → ProbDist Bool ℝ) (n : ℕ) :=
  D.ruleRisk (P n) (A.prior : Measure W) (d n) (A.price n)

def optimum (P : ∀ n, LawFamily W (Y n)) (n : ℕ) :=
  (P n).optimalRisk (A.prior : Measure W) (D.regret (A.price n))

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W] in
theorem moderate (ht : Tendsto T atTop atTop) : Moderate T A.level :=
  ⟨budget_grows ht A.grows A.learns, log_budget ht A.grows A.learns A.positive⟩

theorem own_rate (h : ModerateTests P D.endpoint K T) :
    A.optimum P =Θ[atTop] A.ownRate :=
  D.optimal_rate h.grows A.grows A.positive A.learns A.volume
    (h.scale (A.moderate h.grows)) A.atom A.boundary

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W] in
theorem order_iff (ht : Tendsto T atTop atTop) (h : Moderate T U) :
    A.atLevel U =O[atTop] A.ownRate ↔ U =O[atTop] A.level :=
  cost_order ht A.grows h (A.moderate ht) A.positive A.index

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W] in
theorem level_cost (ht : Tendsto T atTop atTop) (h : Moderate T U)
    {c : ℝ} (hc : 0 < c) :
    A.atLevel U =Θ[atTop] priced A.price (resolution T U c) A.power A.index :=
  cost_scale ht A.grows h hc _ _

theorem own_le (h : ModerateTests P D.endpoint K T) (d : ∀ n, Y n → ProbDist Bool ℝ) :
    A.ownRate =O[atTop] A.risk P d := by
  refine (A.own_rate h).symm.trans_isBigO (isBigO_of_le _ fun n => ?_)
  unfold optimum risk
  rw [Real.norm_of_nonneg ((P n).optimalRisk_nonneg (D.bounded _) _),
    Real.norm_of_nonneg (D.ruleRisk_nonneg _ _ _ _)]
  exact (P n).optimalRisk_le_mixed (D.bounded _) (d n)

end RiskProfile

end Rati.SLT.LawFamily
